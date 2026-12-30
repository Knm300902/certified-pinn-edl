"""Optimisers and training loops shared by all experiments.

Every optimiser sees the loss multiplied by a constant, GAIN / (loss at its start).  A constant factor
leaves the minimisers and the search directions unchanged, but PyTorch's L-BFGS drops a curvature pair
when y.s <= 1e-10 and Adam adds 1e-8 to the gradient scale.  With thin layers the loss itself is that
small, so without the factor both optimisers stall for every formulation.  ABSOLUTE = True switches the
factor off (used only to measure this effect).
"""

from __future__ import annotations

import math
import time

import torch

GAIN = 1e10
ABSOLUTE = False


def _gain(loss_fn):
    """The factor for the loss, from its present value."""
    if ABSOLUTE:
        return 1.0
    with torch.no_grad():
        L = float(loss_fn())
    return GAIN / L if math.isfinite(L) and L > 0 else 1.0


def flat_grads(loss, params, retain=False):
    g = torch.autograd.grad(loss, params, retain_graph=retain, allow_unused=True)
    return [torch.zeros_like(p) if x is None else x for x, p in zip(g, params)]


class SOAP(torch.optim.Optimizer):
    """Adam in the eigenbasis of Shampoo's factors (Vyas et al., 2024).

    Matrices carry a leading batch axis (one per network).  Bias vectors and scalars use Adam.
    """

    def __init__(self, params, lr=3e-3, betas=(0.95, 0.95), eps=1e-8, freq=10):
        super().__init__(params, dict(lr=lr, betas=betas, eps=eps, freq=freq))

    @torch.no_grad()
    def step(self, closure=None):
        for g in self.param_groups:
            b1, b2 = g["betas"]
            for p in g["params"]:
                if p.grad is None:
                    continue
                G = p.grad
                st = self.state[p]
                mat = p.dim() == 3 and min(p.shape[1:]) > 1
                if not st:
                    st["t"] = 0
                    st["m"] = torch.zeros_like(p)
                    st["v"] = torch.zeros_like(p)
                    if mat:
                        st["L"] = torch.zeros(p.shape[0], p.shape[1], p.shape[1], dtype=p.dtype)
                        st["R"] = torch.zeros(p.shape[0], p.shape[2], p.shape[2], dtype=p.dtype)
                if mat and st["t"] == 0 and "QL" not in st:
                    self._factors(st, G, b2)
                    self._basis(st)
                    continue
                st["t"] += 1
                t = st["t"]
                Gp = st["QL"].mT @ G @ st["QR"] if mat else G
                st["m"].lerp_(G, 1 - b1)
                st["v"].mul_(b2).addcmul_(Gp, Gp, value=1 - b2)
                mp = st["QL"].mT @ st["m"] @ st["QR"] if mat else st["m"]
                d = (mp / (1 - b1**t)) / ((st["v"] / (1 - b2**t)).sqrt() + g["eps"])
                if mat:
                    d = st["QL"] @ d @ st["QR"].mT
                p.add_(d, alpha=-g["lr"])
                if mat:
                    self._factors(st, G, b2)
                    if t % g["freq"] == 0:
                        self._basis(st)

    @staticmethod
    def _factors(st, G, b2):
        st["L"].lerp_(G @ G.mT, 1 - b2)
        st["R"].lerp_(G.mT @ G, 1 - b2)

    @staticmethod
    def _basis(st):
        for k, q in (("L", "QL"), ("R", "QR")):
            A = st[k]
            s = A.diagonal(dim1=-2, dim2=-1).mean(-1).clamp_min(1e-300)
            A = A / s[:, None, None]
            st[q] = torch.linalg.eigh(A + 1e-12 * torch.eye(A.shape[-1], dtype=A.dtype))[1]


def run_first_order(params, loss_fn, steps, lr=1e-3, schedule="step", opt="adam", log=None, log_every=500, weight_hook=None, best=True):
    """Adam or SOAP.  schedule 'step': x0.9 every steps/16; 'cosine': to 1e-2 lr."""
    o = torch.optim.Adam(params, lr=lr) if opt == "adam" else SOAP(params, lr=lr)
    bl, bs, G = math.inf, None, None
    for i in range(steps):
        if schedule == "step":
            e = lr * 0.9 ** (i // max(1, steps // 16))
        else:
            e = 0.01 * lr + 0.495 * lr * (1 + math.cos(math.pi * i / steps))
        for g in o.param_groups:
            g["lr"] = e
        if weight_hook is not None:
            weight_hook(i)
        o.zero_grad(set_to_none=True)
        L = loss_fn()
        if not torch.isfinite(L):
            break
        if G is None:
            G = 1.0 if ABSOLUTE else GAIN / max(L.item(), 1e-300)
        (G * L).backward()
        if best and i % 10 == 0 and L.item() < bl:
            bl = L.item()
            bs = [p.detach().clone() for p in params]
        o.step()
        if log is not None and i % log_every == 0:
            log(i, L.item())
    with torch.no_grad():
        cur = loss_fn()
    if best and bs is not None and (not torch.isfinite(cur) or cur.item() > bl):
        with torch.no_grad():
            for p, b in zip(params, bs):
                p.copy_(b)
    return i + 1


def run_lbfgs(params, loss_fn, max_iter=20000, chunk=500, rel=0.02, history=50, log=None, offset=0, max_sec=None):
    """L-BFGS with strong Wolfe search.  Stops when `chunk` iterations lower the loss by
    less than `rel`, when the search fails, or at max_iter.  Returns iterations used."""

    def closure():
        o.zero_grad(set_to_none=True)
        L = G * loss_fn()
        if torch.isfinite(L):
            L.backward()
        else:
            for p in params:
                p.grad = torch.zeros_like(p)
        return L

    def new():
        return torch.optim.LBFGS(
            params,
            lr=1.0,
            max_iter=chunk,
            max_eval=int(1.25 * chunk) + 5,
            history_size=history,
            tolerance_grad=0.0,
            tolerance_change=0.0,
            line_search_fn="strong_wolfe",
        )

    t0 = time.perf_counter()
    G = _gain(loss_fn)
    o = new()
    with torch.no_grad():
        prev = float(loss_fn())
    bl, bs = prev, [p.detach().clone() for p in params]
    done, restarts = 0, 0
    while done < max_iter:
        n0 = o.state[o._params[0]].get("n_iter", 0) if o.state else 0
        try:
            o.step(closure)
        except Exception:
            pass
        n1 = o.state[o._params[0]].get("n_iter", 0)
        used = n1 - n0
        done += max(1, used)
        with torch.no_grad():
            cur = float(loss_fn())
        if math.isfinite(cur) and cur < bl:
            bl = cur
            bs = [p.detach().clone() for p in params]
        if log is not None:
            log(offset + done, cur)
        small = not (cur < (1 - rel) * prev)
        if max_sec is not None and time.perf_counter() - t0 > max_sec:
            break
        if not math.isfinite(cur) or small or used < 3:
            if restarts >= 1:
                break
            restarts += 1  # one restart with fresh curvature pairs
            with torch.no_grad():
                for p, b in zip(params, bs):
                    p.copy_(b)
            G = _gain(loss_fn)
            o = new()
            prev = bl
            continue
        prev = cur
    with torch.no_grad():
        for p, b in zip(params, bs):
            p.copy_(b)
    return done
