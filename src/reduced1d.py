"""E2, E4, E6: single-field layer-adapted PINN with exact boundary conditions.

    lam^2 phi'' = h(phi),  phi'(0) = -K,  phi(1) = 0.

version 'v1' : unscaled trial space of an earlier version of the method
    S(E-E1) + a f0 + x^2(1-x)E N,        f0=(1+xi)exp(-xi),  features x,E,E^(1/2),E^(1/4),sin,cos
version 'v2' : S(E-E1) + a3 f3 + a2 f2 + S (1-E)^2 (1-x) E N,
    f3=(3E-E^3)/2, f2=2E-E^2 (f2 only if h''(0) != 0), features x,E,E^2,E^3,E^5,sin,cos
with E=exp(-x/lam).  Loss is a quadrature of r^2/(lam S^2), so its square root is the
a posteriori bound up to a known factor.  'mean' is the unweighted mean of that version.
"""

from __future__ import annotations

import math
import time

import numpy as np
import torch

from nets import JetMLP, jexp, jmul, jpoly, n_params
from reference import ref_on
from threefield import eval_grid
from train import run_first_order, run_lbfgs


def reaction(name, nu):
    if name == "sym":
        return torch.sinh, torch.cosh
    if name == "2to1":
        return (lambda p: (torch.exp(p) - torch.exp(-2 * p)) / 3, lambda p: (torch.exp(p) + 2 * torch.exp(-2 * p)) / 3)
    if name == "steric":
        return (
            lambda p: torch.sinh(p) / (1 + nu * (torch.cosh(p) - 1)),
            lambda p: (torch.cosh(p) * (1 - nu) + nu) / (1 + nu * (torch.cosh(p) - 1)) ** 2,
        )
    raise ValueError(name)


def colloc(lam, n, shift=0.5):
    """Points x = sinh(g t)/sinh(g) with quadrature weights (midpoint rule in t)."""
    g = max(4.5, -math.log(lam) + 0.4)
    t = (np.arange(n) + shift) / n
    x = np.sinh(g * t) / np.sinh(g)
    w = g * np.cosh(g * t) / np.sinh(g) / n
    return x, w


class Reduced1D:
    def __init__(self, cfg):
        self.c = c = cfg
        self.lam, self.K = c["lam"], c["K"]
        self.S = self.lam * self.K
        self.ver = c.get("ver", "v2")
        self.h, self.dh = reaction(c.get("reaction", "sym"), c.get("nu", 0.0))
        self.asym = c.get("reaction", "sym") == "2to1"
        torch.manual_seed(c["seed"])
        nin = 6 if self.ver == "v1" else 7
        self.net = JetMLP(nin, c.get("width", 40), c.get("depth", 3), zero_out=True)
        self.a = torch.nn.Parameter(torch.zeros(2 if self.asym and self.ver != "v1" else 1))
        self.params = list(self.net.parameters()) + [self.a]
        self.set_points(c.get("n", 1000))

    def basis(self, x):
        l, E1 = self.lam, math.exp(-1 / self.lam)
        one = jpoly(x, [1.0])
        X = jpoly(x, [0.0, 1.0])
        om = jpoly(x, [1.0, -1.0])
        E = jexp(None, x, -1 / l)
        tp = 2 * math.pi
        s, c = torch.sin(tp * x), torch.cos(tp * x)
        sj, cj = torch.stack([s, tp * c, -tp * tp * s]), torch.stack([c, -tp * s, -tp * tp * c])
        base = self.S * (E - one * E1)
        if self.ver == "v1":
            f0 = torch.stack([(1 + x / l) * E[0] - (1 + 1 / l) * E1, -x / l**2 * E[0], (x / l - 1) / l**2 * E[0]])
            modes = [f0]
            env = jmul(jmul(jpoly(x, [0, 0, 1.0]), om), E)
            feats = [X, E, jexp(None, x, -0.5 / l), jexp(None, x, -0.25 / l), sj, cj]
        else:
            E2, E3, E5 = (jexp(None, x, -k / l) for k in (2, 3, 5))
            f3 = 1.5 * E - 0.5 * E3 - one * (1.5 * E1 - 0.5 * E1**3)
            f2 = 2 * E - E2 - one * (2 * E1 - E1**2)
            modes = [f3, f2] if self.asym else [f3]
            q = one - E
            env = self.S * jmul(jmul(jmul(q, q), om), E)
            feats = [X, E, E2, E3, E5, sj, cj]
        return base, modes, env, torch.stack(feats, -1)

    def set_points(self, n, points="mid"):
        self.n = n
        if self.ver == "v1" and self.c.get("loss", "quad") == "mean":
            g = max(4.5, -math.log(self.lam) + 0.4)
            t = np.linspace(0, 1, n)
            x = np.sinh(g * t) / np.sinh(g)
            w = np.full(n, 4.0 / n)  # mean of (2 lam^2 phi''-2 sinh)^2
        else:
            x, w = colloc(self.lam, n)
            w = w / (self.lam * self.S**2)
        self.x, self.w = torch.tensor(x), torch.tensor(w)
        self.B = self.basis(self.x)

    def phi(self, B):
        base, modes, env, F = B
        u = self.net(F)[0]
        return base + sum(a * m for a, m in zip(self.a, modes)) + jmul(env, u)

    def res(self, p):
        return self.lam**2 * p[2] - self.h(p[0])

    def loss(self):
        r = self.res(self.phi(self.B))
        return (self.w * r * r).sum()

    @torch.no_grad()
    def certificate(self, nsub=48):
        """||r||, ||v|| on an independent rule of ~1e4 nodes, and m = min h' over the range
        [min(0,v), max(0,v)] extended by the sup-norm bound (needed only when h' can be < 1)."""
        if getattr(self, "_nsub", None) != nsub:
            xe, we = eval_grid(self.lam, sub=nsub)
            self.xe, self.we, self._nsub = torch.tensor(xe), torch.tensor(we), nsub
            self.Be = self.basis(self.xe)
            self.pe = torch.tensor(ref_on(self.lam, self.K, xe, self.c.get("reaction", "sym"), self.c.get("nu", 0.0)))
        p = self.phi(self.Be)
        r = self.res(p)
        nrm = lambda f: float(torch.sqrt((self.we * f * f).sum()))
        eta, nv, rinf = nrm(r), nrm(p[0]), float(r.abs().max())
        m = 1.0
        if self.c.get("reaction", "sym") != "sym":
            # phi* lies between 0 and the Grahame value (maximum principle); known without phi*
            from reference import REACTIONS, grahame, steric

            H = (steric(self.c["nu"]) if self.c["reaction"] == "steric" else REACTIONS[self.c["reaction"]])[2]
            g = grahame(H, abs(self.S), sign=np.sign(self.K))
            lo = min(0.0, float(p[0].min()), g)
            hi = max(0.0, float(p[0].max()), g)
            m = float(self.dh(torch.linspace(lo, hi, 20001)).min())
        b = eta / m
        e = p[0] - self.pe
        return dict(
            eta=eta,
            m=m,
            bound_abs=b,
            bound_rel=b / (nv - b) if nv > b else float("inf"),
            bound_inf=rinf / m,
            err_abs=nrm(e),
            err_phi=nrm(e) / nrm(self.pe),
            linf_abs=float(e.abs().max()),
            linf_phi=float(e.abs().max() / self.pe.abs().max()),
            ref_phi=nrm(self.pe),
            dense_mean=float((self.we * r * r).sum() / (self.lam * self.S**2)),
        )


def run(cfg):
    torch.set_default_dtype(torch.float64)
    t0 = time.perf_counter()
    m = Reduced1D(cfg)
    hist = []

    def log(i, L):
        c = m.certificate()
        hist.append([i, m.n, L, c["dense_mean"], c["err_phi"], c["bound_rel"], time.perf_counter() - t0])

    ada, lb = cfg.get("adam", 3000), cfg.get("lbfgs", 2000)
    run_first_order(m.params, m.loss, ada, lr=cfg.get("lr", 1e-3), schedule="cosine", log=log, log_every=max(1, ada // 10))
    it = 0
    if not cfg.get("adaptive", False):
        it = run_lbfgs(m.params, m.loss, max_iter=lb, chunk=min(250, max(5, lb)), rel=-1.0 if lb < 250 else 0.02, log=log, offset=ada)
        rounds = 1
    else:
        # certified loop: stop on the bound, refine the points when the dense residual
        # exceeds the training residual (aliasing), otherwise keep optimising
        tol, rounds, stall = cfg.get("tol", 1e-4), 0, 0
        while rounds < cfg.get("max_rounds", 12):
            k = run_lbfgs(m.params, m.loss, max_iter=lb, chunk=250, rel=0.05, log=log, offset=ada + it)
            it += k
            rounds += 1
            c = m.certificate()
            L = float(m.loss().detach())
            if c["bound_rel"] <= tol:
                break
            if c["dense_mean"] > 2 * L and m.n < 8000:
                m.set_points(2 * m.n)
                stall = 0
            else:
                stall += 1
                if stall >= 2:
                    break
    out = m.certificate(nsub=96)
    out.update(
        loss=float(m.loss().detach()),
        n_final=m.n,
        rounds=rounds,
        lbfgs_iters=it,
        a=[float(v) for v in m.a.detach()],
        params=n_params(m.net) + m.a.numel(),
        time=time.perf_counter() - t0,
    )
    x = np.unique(np.concatenate([[0.0], np.geomspace(1e-2 * m.lam, 1, 300)]))
    with torch.no_grad():
        B = m.basis(torch.tensor(x))
        p = m.phi(B)
        N = m.net(B[3])[0, 0]
    return out, dict(history=np.array(hist), x=x, phi=p[0].numpy(), res=m.res(p).numpy(), net=N.numpy())
