"""Tanh networks that propagate value, first and second derivatives in one forward pass.

A field is carried as a stack of channels.  In 1D the channels are (u, u_x, u_xx); in 2D
they are (u, u_x, u_y, u_xx, u_yy).  Only the loss gradient needs reverse mode, which is
several times cheaper than nested reverse-mode differentiation and gives the same numbers
(see tests/test_core.py).
"""

from __future__ import annotations

import math

import torch
import torch.nn as nn


class _JetFn(torch.autograd.Function):
    """The same map as JetMLP._plain with a hand-written reverse pass (inputs are constants).

    With a=hW+b, t=tanh(a), g=1-t^2 the layer output is (t, g a', g(a''-2t a'^2)).
    """

    @staticmethod
    def forward(ctx, jet, d, *par):
        L = len(par) // 2
        W, b = par[:L], par[L:]
        M, C, n = jet.shape[0], jet.shape[1], jet.shape[2]
        h, keep = jet, []
        for i in range(L):
            a = torch.bmm(h.reshape(M, C * n, -1), W[i]).view(M, C, n, -1)
            a[:, :1] += b[i]
            if i == L - 1:
                keep.append((h, None, None, None))
                break
            t = torch.tanh(a[:, :1])
            g = 1.0 - t * t
            o = a.clone()
            o[:, :1] = t
            if C > 1 + d:
                q = a[:, 1 : 1 + d].square()
                q *= t
                q *= 2.0
                o[:, 1 + d :] -= q
            if C > 1:
                o[:, 1:] *= g
            keep.append((h, a, t, g))
            h = o
        ctx.keep, ctx.W, ctx.d = keep, W, d
        return a[..., 0]

    @staticmethod
    def backward(ctx, G):
        W, d = ctx.W, ctx.d
        L = len(W)
        M, C, n = G.shape
        gW, gb = [None] * L, [None] * L
        B = G.unsqueeze(-1)
        for i in range(L - 1, -1, -1):
            h, a, t, g = ctx.keep[i]
            if a is not None:  # B holds d/d(output of the activation)
                if C > 1:
                    v = B[:, :1].clone()
                    af, Bf = a[:, 1 : 1 + d], B[:, 1 : 1 + d]
                    x = af * Bf
                    if C > 1 + d:
                        as_, Bs = a[:, 1 + d :], B[:, 1 + d :]
                        x += as_ * Bs
                        y = af * Bs  # a' S
                        z = (y * af).sum(1, keepdim=True)
                        v -= 2.0 * z * (1.0 - 3.0 * t * t)
                        y *= t
                        y *= 4.0
                        B = B.clone()
                        B[:, 1 : 1 + d] -= y
                    x = x.sum(1, keepdim=True)
                    x *= t
                    x *= 2.0
                    v -= x
                    B = B * g
                    v *= g
                    B[:, :1] = v
                else:
                    B = B * g
            Bm = B.reshape(M, C * n, -1)
            gW[i] = torch.bmm(h.reshape(M, C * n, -1).mT, Bm)
            gb[i] = B[:, :1].sum(2, keepdim=True)
            if i > 0:
                B = torch.bmm(Bm, W[i].mT).view(M, C, n, -1)
        return (None, None, *gW, *gb)


class JetMLP(nn.Module):
    """``n_nets`` independent tanh networks of equal size, evaluated in one batched product.

    Initialisation is Xavier-uniform with zero bias.
    """

    def __init__(self, in_dim, width, depth, n_nets=1, zero_out=False, n_first=1):
        super().__init__()
        sizes = [in_dim] + [width] * depth + [1]
        self.n_first = n_first  # number of first-derivative channels
        self.W = nn.ParameterList()
        self.b = nn.ParameterList()
        for i, (a, c) in enumerate(zip(sizes[:-1], sizes[1:])):
            lim = math.sqrt(6.0 / (a + c))
            w = torch.empty(n_nets, a, c).uniform_(-lim, lim)
            if zero_out and i == depth:
                w.zero_()
            self.W.append(nn.Parameter(w))
            self.b.append(nn.Parameter(torch.zeros(n_nets, 1, 1, c)))

    def forward(self, jet):
        """jet: (channels, points, in_dim) or (n_nets, channels, points, in_dim).

        Returns (n_nets, channels, points).
        """
        M = self.W[0].shape[0]
        if jet.dim() == 3:
            jet = jet.unsqueeze(0).expand(M, -1, -1, -1)
        if not jet.requires_grad:
            return _JetFn.apply(jet, self.n_first, *self.W, *self.b)
        return self._plain(jet)

    def _plain(self, jet):
        M = self.W[0].shape[0]
        C, n = jet.shape[1], jet.shape[2]
        d = self.n_first
        h = jet
        last = len(self.W) - 1
        for i, (W, b) in enumerate(zip(self.W, self.b)):
            h = torch.bmm(h.reshape(M, C * n, -1), W).reshape(M, C, n, -1)
            v = h[:, :1] + b
            if i == last:
                h = torch.cat([v, h[:, 1:]], 1) if C > 1 else v
                break
            t = torch.tanh(v)
            if C == 1:
                h = t
                continue
            s = 1.0 - t * t
            f = h[:, 1 : 1 + d]
            if C == 1 + d:
                h = torch.cat([t, s * f], 1)
            else:
                g = h[:, 1 + d :]
                h = torch.cat([t, s * f, s * (g - 2.0 * t * f * f)], 1)
        return h[..., 0]


def jmul(a, b, d=1):
    """Product rule for jets whose first axis is (value, d first derivatives, d second)."""
    v = a[:1] * b[:1]
    f = a[1 : 1 + d] * b[:1] + a[:1] * b[1 : 1 + d]
    if a.shape[0] == 1 + d:
        return torch.cat([v, f], 0)
    s = a[1 + d :] * b[:1] + 2.0 * a[1 : 1 + d] * b[1 : 1 + d] + a[:1] * b[1 + d :]
    return torch.cat([v, f, s], 0)


def jexp(a, x, rate, scale=1.0):
    """Jet of scale*exp(rate*x) in 1D."""
    e = scale * torch.exp(rate * x)
    return torch.stack([e, rate * e, rate * rate * e])


def jpoly(x, coeffs):
    """Jet of a polynomial given by ascending coefficients."""
    v = torch.zeros_like(x)
    f = torch.zeros_like(x)
    s = torch.zeros_like(x)
    for k, c in enumerate(coeffs):
        v = v + c * x**k
        if k >= 1:
            f = f + c * k * x ** (k - 1)
        if k >= 2:
            s = s + c * k * (k - 1) * x ** (k - 2)
    return torch.stack([v, f, s])


def n_params(module):
    return sum(p.numel() for p in module.parameters())
