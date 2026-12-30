"""E8: one network for all wall charges, packing fractions and Debye lengths.

    lam^2 phi'' = h_nu(phi), phi'(0)=-S/lam, phi(1)=0,  h_nu = sinh/(1+nu(cosh-1)),
    S in [0.2,5] (log-uniform), nu in [0,0.2], lam in [1e-3,5e-2] (log-uniform).
Trial: S (E-E1) + (phi0-S) f3 + S (1-E)^2 (1-x) E N(E,E^2,E^3,x,log S,nu,phi0/S),
phi0 from the Grahame relation, cosh(phi0) = 1 + (exp(nu S^2/2)-1)/nu.
Every query returns the potential and the a posteriori bound; no reference solution is used.
"""

from __future__ import annotations

import math
import time

import numpy as np
import torch

from nets import JetMLP, jmul, n_params
from reference import ref_on
from threefield import eval_grid
from train import run_first_order, run_lbfgs

LO = np.array([math.log(0.2), 0.0, math.log(1e-3)])
HI = np.array([math.log(5.0), 0.2, math.log(5e-2)])


def h(p, nu):
    return torch.sinh(p) / (1 + nu * (torch.cosh(p) - 1))


def dh(p, nu):
    c = torch.cosh(p)
    return (c * (1 - nu) + nu) / (1 + nu * (c - 1)) ** 2


def wall_potential(S, nu):
    a = S * S / 2
    c = 1 + torch.where(nu > 1e-12, torch.expm1(nu * a) / nu.clamp_min(1e-12), a)
    return torch.acosh(c)


class Param1D:
    def __init__(self, cfg):
        torch.manual_seed(cfg["seed"])
        self.net = JetMLP(8, cfg.get("width", 48), cfg.get("depth", 4), zero_out=True)
        self.params = list(self.net.parameters())
        self.rng = np.random.default_rng(1000 + cfg["seed"])

    def batch(self, np_, nx):
        q = LO + (HI - LO) * self.rng.random((np_, 3))
        lam = np.exp(q[:, 2:3])
        g = np.maximum(4.5, -np.log(lam) + 0.4)
        t = (np.arange(nx)[None] + self.rng.random((np_, 1))) / nx
        x = np.sinh(g * t) / np.sinh(g)
        w = g * np.cosh(g * t) / np.sinh(g) / nx
        return self.basis(x, np.exp(q[:, 0:1]), q[:, 1:2], lam, w / np_)

    def basis(self, x, S, nu, lam, w):
        x, S, nu, lam, w = (torch.tensor(np.broadcast_to(a, x.shape).reshape(-1).copy()) for a in (x, S, nu, lam, w))
        z, o = torch.zeros_like(x), torch.ones_like(x)
        E1 = torch.exp(-1 / lam)
        ex = lambda k: torch.stack([torch.exp(-k * x / lam), -k / lam * torch.exp(-k * x / lam), (k / lam) ** 2 * torch.exp(-k * x / lam)])
        E, E2, E3, E5 = ex(1), ex(2), ex(3), ex(5)
        one, X, om = torch.stack([o, z, z]), torch.stack([x, o, z]), torch.stack([1 - x, -o, z])
        p0 = wall_potential(S, nu)
        f3 = 1.5 * E - 0.5 * E3 - one * (1.5 * E1 - 0.5 * E1**3)
        base = S * (E - one * E1) + (p0 - S) * f3
        env = S * jmul(jmul(jmul(one - E, one - E), om), E)
        cst = lambda a: torch.stack([a, z, z])
        F = torch.stack([E, E2, E3, E5, X, cst(torch.log(S) / 1.6), cst(10 * nu - 1), cst(p0 / S)], -1)
        return dict(base=base, env=env, F=F, S=S, nu=nu, lam=lam, w=w / (lam * S * S))

    def phi(self, B):
        return B["base"] + jmul(B["env"], self.net(B["F"])[0])

    def loss(self, B):
        p = self.phi(B)
        r = B["lam"] ** 2 * p[2] - h(p[0], B["nu"])
        return (B["w"] * r * r).sum()


def run(cfg):
    torch.set_default_dtype(torch.float64)
    t0 = time.perf_counter()
    m = Param1D(cfg)
    hist = []
    ada, lb = cfg.get("adam", 20000), cfg.get("lbfgs", 3000)
    cur = {}

    def resample(i):
        cur["B"] = m.batch(cfg.get("np", 48), cfg.get("nx", 64))

    log = lambda i, L: hist.append([i, L, time.perf_counter() - t0])
    run_first_order(
        m.params,
        lambda: m.loss(cur["B"]),
        ada,
        lr=2e-3,
        schedule="cosine",
        weight_hook=resample,
        log=log,
        log_every=max(1, ada // 40),
        best=False,
    )
    B = m.batch(cfg.get("np_lb", 256), cfg.get("nx", 64))
    it = run_lbfgs(m.params, lambda: m.loss(B), max_iter=lb, chunk=250, rel=0.01, log=log, offset=ada)
    train = time.perf_counter() - t0
    # independent test set with a fixed seed, the same for every training seed
    rng = np.random.default_rng(987654)
    nt = cfg.get("ntest", 400)
    q = LO + (HI - LO) * rng.random((nt, 3))
    rows, tq = [], 0.0
    for a, nu, b in q:
        S, lam = math.exp(a), math.exp(b)
        x, w = eval_grid(lam, sub=8, q=10)
        t1 = time.perf_counter()
        with torch.no_grad():
            G = m.basis(x[None], np.array([[S]]), np.array([[nu]]), np.array([[lam]]), w[None])
            p = m.phi(G)
            r = (lam**2 * p[2] - h(p[0], G["nu"])).numpy()
            top = max(float(p[0].abs().max()), float(wall_potential(torch.tensor(S), torch.tensor(nu))))
            mm = min(1.0, float(dh(torch.linspace(0, top, 2001), torch.tensor(nu)).min()))
        eta = math.sqrt((w * r * r).sum()) / mm
        v = p[0].numpy()
        nv = math.sqrt((w * v * v).sum())
        tq += time.perf_counter() - t1
        ref = ref_on(lam, S / lam, x, "steric" if nu > 1e-9 else "sym", nu)
        err = math.sqrt((w * (v - ref) ** 2).sum()) / math.sqrt((w * ref * ref).sum())
        rows.append([S, nu, lam, err, eta / (nv - eta) if nv > eta else np.inf, mm, float(v.min())])
    R = np.array(rows)
    out = dict(
        median_err=float(np.median(R[:, 3])),
        max_err=float(R[:, 3].max()),
        p95_err=float(np.quantile(R[:, 3], 0.95)),
        median_bound=float(np.median(R[:, 4])),
        max_bound=float(R[:, 4].max()),
        violations=int((R[:, 3] > R[:, 4]).sum()),
        min_phi=float(R[:, 6].min()),
        cert_1e2=float((R[:, 4] < 1e-2).mean()),
        cert_1e3=float((R[:, 4] < 1e-3).mean()),
        t_query=tq / nt,
        t_train=train,
        lbfgs_iters=it,
        params=n_params(m.net),
        time=time.perf_counter() - t0,
    )
    return out, dict(history=np.array(hist), table=R)
