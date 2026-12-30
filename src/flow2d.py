"""E5: heterogeneous-wall electroosmotic flow, factorial test of the two layer treatments.

    lam^2 lap(phi) = sinh(phi), phi = zeta(x) on both walls;
    -grad p + lap(u) = lam^-2 sinh(phi) e_x, div u = 0, u = 0 on the walls, periodic in x.
Factor A (potential): 'poly'  zeta + z0 4y(1-y) N, smooth features;
                      'layer' local Debye-Hueckel lift + z0 (1-Eb)(1-Et)(Eb+Et) N, layer features.
Factor B (velocity) : 'direct' u = z0 4y(1-y) N_u, smooth features;
                      'dirlay' as 'direct' with the layer exponentials added to the features;
                      'split'  u = (phi - zeta) + z0 4y(1-y) N_u (Helmholtz-Smoluchowski split).
Every arm has the same networks, points, learning rates and iteration budgets.
"""

from __future__ import annotations

import math
import time

import numpy as np
import torch

from nets import JetMLP, jmul, n_params
from reference import eval_2d, graded_breaks, solve_2d
from train import run_first_order, run_lbfgs

L, H = 2.0, 1.0
_REF = {}


def cut(G, s):
    return {k: v[:, s] for k, v in G.items()}


def ygrid(lam, ny):
    """Tanh-graded cells: centres and widths."""
    g = max(3.0, min(4.3, 0.5 * (-math.log(lam) + 1.5)))
    e = np.linspace(0, 1, ny + 1)
    f = 0.5 * (1 + np.tanh(g * (2 * e - 1)) / math.tanh(g))
    f[0], f[-1] = 0, 1
    return 0.5 * (f[1:] + f[:-1]), np.diff(f)


def infsup(L=L, H=H):
    """Inf-sup constant of the divergence on the periodic channel (no slip at the walls).

    For an eigenvalue s != 1 of div Lap^-1 grad the pressure is harmonic, cosh(ky) or sinh(ky)
    about the centre line, which gives s = (1 -+ kH/sinh(kH))/2.  The smallest is at k=2 pi/L.
    """
    q = 2 * math.pi * H / L
    return math.sqrt(0.5 * (1 - q / math.sinh(q)))


class Flow2D:
    def __init__(self, cfg):
        self.c = c = cfg
        self.lam, self.z0, self.al = c["lam"], abs(c.get("zeta0", -2.0)), c.get("alpha", 0.5)
        self.sg = math.copysign(1.0, c.get("zeta0", -2.0))
        self.A, self.B = c["pot"], c["vel"]
        torch.manual_seed(c["seed"])
        wd, d = c.get("width", 40), c.get("depth", 3)
        self.np = JetMLP(10 if self.A == "layer" else 7, wd, d, zero_out=self.A == "layer", n_first=2)
        self.nf = JetMLP(10 if self.B == "dirlay" else 7, wd, d, n_nets=3, n_first=2)
        nx, ny = c.get("nx", 20), c.get("ny", 160)
        y, hy = ygrid(self.lam, ny)
        x = (np.arange(nx) + 0.5) * L / nx
        self.X, self.Y = [torch.tensor(v.ravel()) for v in np.meshgrid(x, y, indexing="ij")]
        self.w = torch.tensor(np.tile(hy * L / nx, nx) / (L * H))  # mean over the channel
        self.geo = self.geometry(self.X, self.Y)

    def geometry(self, X, Y):
        z, o = torch.zeros_like(X), torch.ones_like(X)
        fx = lambda v, d, dd: torch.stack([v, d, z, dd, z])
        fy = lambda v, d, dd: torch.stack([v, z, d, z, dd])
        k = 2 * math.pi / L
        p = math.pi / H
        l = self.lam
        c, s, c2, s2 = torch.cos(k * X), torch.sin(k * X), torch.cos(2 * k * X), torch.sin(2 * k * X)
        smooth = [
            fx(c, -k * s, -k * k * c),
            fx(s, k * c, -k * k * s),
            fx(c2, -2 * k * s2, -4 * k * k * c2),
            fx(s2, 2 * k * c2, -4 * k * k * s2),
            fy(2 * Y / H - 1, 2 / H * o, z),
            fy(torch.sin(p * Y), p * torch.cos(p * Y), -p * p * torch.sin(p * Y)),
            fy(torch.cos(p * Y), -p * torch.sin(p * Y), -p * p * torch.cos(p * Y)),
        ]

        def pair(m):
            a, b = torch.exp(-m * Y / l), torch.exp(-m * (H - Y) / l)
            q = m / l
            return fy(a + b, q * (b - a), q * q * (a + b))

        layer = [pair(1), pair(2), pair(3)]
        zj = self.sg * self.z0 * fx(1 + self.al * c, -self.al * k * s, -self.al * k * k * c)
        eb, et = torch.exp(-Y / l), torch.exp(-(H - Y) / l)
        one = fy(o, z, z)
        g = jmul(jmul(one - fy(eb, -eb / l, eb / l**2), one - fy(et, et / l, et / l**2), 2), pair(1), 2)
        poly = fy(4 * Y * (H - Y) / H**2, 4 * (H - 2 * Y) / H**2, -8 / H**2 * o)
        base = jmul(zj, pair(1), 2) / (1 + math.exp(-H / l))
        return dict(smooth=torch.stack(smooth, -1), layer=torch.stack(smooth + layer, -1), zeta=zj, g=g, poly=poly, base=base)

    def phi(self, G):
        if self.A == "layer":
            return G["base"] + self.z0 * jmul(G["g"], self.np(G["layer"])[0], 2)
        return G["zeta"] + self.z0 * jmul(G["poly"], self.np(G["smooth"])[0], 2)

    def flow(self, G, ph):
        u = self.nf(G["layer"] if self.B == "dirlay" else G["smooth"])
        U = self.z0 * jmul(G["poly"], u[0], 2)
        V = self.z0 * jmul(G["poly"], u[1], 2)
        if self.B == "split":
            U = U + ph - G["zeta"]
        return U, V, 5 * self.z0 * u[2]

    def blocked(self, f, params):
        """Loss closure that evaluates cache-sized blocks of points and accumulates gradients.

        Returns a function giving a scalar whose backward() installs the accumulated gradient.
        """
        N, nb = self.X.numel(), 330
        parts = [slice(a, min(a + nb, N)) for a in range(0, N, nb)]

        class Total(torch.autograd.Function):
            @staticmethod
            def forward(ctx, *p):
                with torch.enable_grad():
                    ctx.g, tot = [torch.zeros_like(t) for t in p], 0.0
                    for s in parts:
                        L = f(s)
                        for a, b in zip(ctx.g, torch.autograd.grad(L, params)):
                            a += b
                        tot += float(L.detach())
                return torch.tensor(tot)

            @staticmethod
            def backward(ctx, g):
                return tuple(g * t for t in ctx.g)

        return lambda: Total.apply(*params)

    def loss_pb(self, s=slice(None)):
        p = self.phi(cut(self.geo, s))
        r = self.lam**2 * (p[3] + p[4]) - torch.sinh(p[0])
        return (self.w[s] * r * r).sum() / (self.lam * self.z0**2)

    def loss_flow(self, s=slice(None)):
        G, ph = cut(self.geo, s), self.ph[:, s]
        U, V, P = self.flow(G, ph)
        if self.B == "split":  # exact cancellation of the double-layer force
            rx = (-P[1] + (U[3] + U[4]) - (ph[3] + ph[4])) / self.z0
        else:  # unreduced momentum balance, residual scaled by lam^2
            rx = (self.lam**2 * (-P[1] + U[3] + U[4]) - torch.sinh(ph[0])) / self.z0
        ry = (-P[2] + V[3] + V[4]) / self.z0
        dv = (U[1] + V[2]) / self.z0
        w = self.w[s]  # the pressure enters through its gradient only: no gauge term
        return (w * rx * rx).sum() + (w * ry * ry).sum() + 10 * (w * dv * dv).sum()

    @torch.no_grad()
    def evaluate(self, full=False):
        key = (self.lam, self.sg * self.z0, self.al)
        if key not in _REF:
            sol = solve_2d(self.lam, z0=key[1], a=self.al)
            b = graded_breaks(self.lam, H / 2)
            b = np.concatenate([np.linspace(p, r, 5)[:-1] for p, r in zip(b[:-1], b[1:])] + [[H / 2]])
            g, wg = np.polynomial.legendre.leggauss(10)
            h = np.diff(b)
            y = (b[:-1, None] + h[:, None] * (g + 1) / 2).ravel()
            wy = (h[:, None] * wg / 2).ravel()
            y, wy = np.concatenate([y, (H - y)[::-1]]), np.concatenate([wy, wy[::-1]])
            nx = 64
            x = np.arange(nx) * L / nx
            _REF[key] = (x, y, wy, *[f.ravel() for f in eval_2d(sol, x, y)])
        x, y, wy, pr, ur, vr = _REF[key]
        X, Y = [torch.tensor(v.ravel()) for v in np.meshgrid(x, y, indexing="ij")]
        W = np.tile(wy * L / len(x), len(x))
        G = self.geometry(X, Y)
        p = self.phi(G)
        U, V, P = self.flow(G, p)
        nrm = lambda a: float(np.sqrt((W * np.asarray(a) ** 2).sum()))
        rel = lambda a, b: nrm(a[0].numpy() - b) / nrm(b)
        rpb = (self.lam**2 * (p[3] + p[4]) - torch.sinh(p[0])).numpy()
        rx = (-P[1] + U[3] + U[4] - p[3] - p[4]).numpy()
        ry = (-P[2] + V[3] + V[4]).numpy()
        D = (U[1] + V[2]).numpy()
        n_pb, n_r, n_D = nrm(rpb), math.hypot(nrm(rx), nrm(ry)), nrm(D)
        eu, ev, ep = nrm(U[0].numpy() - ur), nrm(V[0].numpy() - vr), nrm(p[0].numpy() - pr)
        out = dict(
            err_phi=rel(p, pr),
            err_u=rel(U, ur),
            err_v=rel(V, vr),
            abs_phi=ep,
            abs_vel=math.hypot(eu, ev),
            ref_vel=math.hypot(nrm(ur), nrm(vr)),
            ref_phi=nrm(pr),
            n_rpb=n_pb,
            n_r=n_r,
            n_D=n_D,
            vmax=float(V[0].abs().max()),
            vmax_ref=float(np.abs(vr).max()),
        )
        return out


def run(cfg):
    torch.set_default_dtype(torch.float64)
    beta = infsup()
    t0 = time.perf_counter()
    m = Flow2D(cfg)
    hist = []
    log = lambda st: lambda i, l: hist.append([st, i, l, time.perf_counter() - t0])
    a1, l1, a2, l2 = cfg.get("budget", (2500, 1000, 3000, 1500))
    pp = list(m.np.parameters())
    f1 = m.blocked(m.loss_pb, pp)
    run_first_order(pp, f1, a1, lr=1e-3, schedule="cosine", log=log(0), log_every=250)
    run_lbfgs(pp, f1, max_iter=l1, chunk=max(20, l1 // 4), rel=-1.0, log=log(0), offset=a1)
    t1 = time.perf_counter() - t0
    with torch.no_grad():
        m.ph = m.phi(m.geo).detach()
    pf = list(m.nf.parameters())
    f2 = m.blocked(m.loss_flow, pf)
    run_first_order(pf, f2, a2, lr=1e-3, schedule="cosine", log=log(1), log_every=250)
    run_lbfgs(pf, f2, max_iter=l2, chunk=max(20, l2 // 4), rel=-1.0, log=log(1), offset=a2)
    o = m.evaluate()
    grad_bound = H / math.pi * o["n_r"] + o["n_rpb"] / (2 * m.lam) + 2 / beta * o["n_D"]
    o.update(
        loss_pb=float(m.loss_pb().detach()),
        loss_flow=float(m.loss_flow().detach()),
        beta=beta,
        bound_phi=o["n_rpb"],
        bound_vel=H / math.pi * grad_bound,
        params=n_params(m.np) + n_params(m.nf),
        time_pb=t1,
        time=time.perf_counter() - t0,
    )
    y = np.unique(np.concatenate([np.geomspace(1e-2 * m.lam, 0.5, 120), 1 - np.geomspace(1e-2 * m.lam, 0.5, 120), [0, 1]]))
    x = np.linspace(0, L, 41)
    with torch.no_grad():
        X, Y = [torch.tensor(v.ravel()) for v in np.meshgrid(x, y, indexing="ij")]
        G = m.geometry(X, Y)
        p = m.phi(G)
        U, V, P = m.flow(G, p)
    sh = lambda a: a[0].numpy().reshape(len(x), len(y)).astype(np.float32)
    return o, dict(history=np.array(hist), x=x, y=y, phi=sh(p), u=sh(U), v=sh(V))
