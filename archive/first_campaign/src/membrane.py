"""E7: steady PNP with a non-zero ion flux through an ion-selective interface.

    2 lam^2 phi'' + C1 - C2 = 0,  C1' + C1 phi' = -J,  C2' - C2 phi' = 0,
    phi(0)=-K, phi(1)=0, C1(0)=c10, C1(1)=C2(1)=1.
Exact reduction: C2 = exp(phi) and C1 + C2 = lam^2 phi'^2 - J x + A, hence
    R := 2 lam^2 phi'' + lam^2 phi'^2 - 2 exp(phi) - J x + A = 0            (*)
    A = c10 + exp(-K) - lam^2 phi'(0)^2,   J = lam^2 phi'(1)^2 + A - 2.
With w=exp(phi/2), (*) reads 4 lam^2 w'' = 2 w^3 + (J x - A) w (Painleve II).

method 'three'   : three networks, NP and Poisson residuals, penalties (as in the baseline)
method 'slotboom': phi and the electrochemical potential mu1 (the manuscript folder's
                   Membrane_RBM), global flux by quadrature
method 'reduced' : (*) for phi alone, J and A read off the trial slopes
base   'linear'  : -K(1-x);  'matched': outer linear salt profile plus tanh layer
"""
from __future__ import annotations

import math
import time

import numpy as np
import torch

from nets import JetMLP, jexp, jmul, jpoly, n_params
from reference import solve_membrane
from train import run_first_order, run_lbfgs

_REF = {}


def grid(lam, n):
    """Points clustered at x=0 (and mildly at x=1) with quadrature weights."""
    t = (np.arange(n) + 0.5) / n
    g = max(4.0, -math.log(lam) + 0.4)
    # mixture map: 80 % sinh-graded at the interface, 20 % uniform
    x = 0.8 * np.sinh(g * t) / np.sinh(g) + 0.2 * t ** 2 * (1.5 - 0.5 * t)
    w = (0.8 * g * np.cosh(g * t) / np.sinh(g) + 0.2 * (3 * t - 1.5 * t * t)) / n
    return x, w


class Membrane:
    def __init__(self, cfg):
        self.c = c = cfg
        self.lam, self.K, self.c10 = c["lam"], c["K"], c.get("c10", 2.0)
        self.method, self.base = c["method"], c.get("base", "matched")
        torch.manual_seed(c["seed"])
        x, w = grid(self.lam, c.get("n", 1000))
        self.x, self.w = torch.tensor(np.concatenate([[0.0], x, [1.0]])), torch.tensor(np.concatenate([[0.0], w, [0.0]]))
        self.c0 = math.sqrt(self.c10 * math.exp(-self.K))
        nw = c.get("width", 40); d = c.get("depth", 3)
        nf = self.feats(self.x[:2]).shape[-1]
        if self.method == "three":
            self.net = JetMLP(1, nw, d, n_nets=3)
        elif self.method == "slotboom":
            self.net = JetMLP(nf, nw, d, n_nets=2, zero_out=True)
        else:
            self.net = JetMLP(nf, nw, d, n_nets=1, zero_out=True)
        self.params = list(self.net.parameters())
        self.F = None

    def feats(self, x):
        l = self.lam
        lloc = min(l / math.sqrt(self.c0), 1.0)
        lsc = min(max(l ** (2 / 3), l), 1.0)
        X = jpoly(x, [0.0, 1.0])
        s, c, p = torch.sin(math.pi * x), torch.cos(math.pi * x), math.pi
        L = [X, jexp(None, x, -1 / l), jexp(None, x, -1 / lloc), jexp(None, x, -1 / lsc), jexp(None, x, -0.25 / lsc),
             torch.stack([s, p * c, -p * p * s]), torch.stack([c, -p * s, -p * p * c])]
        # log of the outer salt profile
        q = 1 / (self.c0 + (1 - self.c0) * x); a = 1 - self.c0
        L.append(torch.stack([-torch.log(q), a * q, -(a * q) ** 2]) / max(1.0, -math.log(self.c0)))
        return torch.stack(L, -1)

    def phi_base(self, x):
        K = self.K
        if self.base == "linear" or self.method == "slotboom":
            return jpoly(x, [-K, K])
        c0, a = self.c0, 1 - self.c0
        q = 1 / (c0 + a * x)
        out = torch.stack([-torch.log(q), a * q, -(a * q) ** 2])
        k = math.sqrt(c0) / (2 * self.lam)
        z0 = math.atanh(math.exp(-K / 2) / math.sqrt(c0))
        z = k * x + z0
        sh = 1 / torch.sinh(2 * z)                      # d/dz ln tanh z = 2/sinh(2z)
        lay = torch.stack([2 * torch.log(torch.tanh(z)), 4 * k * sh, -8 * k * k * sh * sh * torch.cosh(2 * z)])
        lay = torch.where(torch.isfinite(lay), lay, torch.zeros_like(lay))
        end = 2 * math.log(math.tanh(k + z0))
        return out + lay - end * jpoly(x, [0.0, 1.0])

    def prep(self, x):
        g = jmul(jpoly(x, [1.0]) - jexp(None, x, -1 / self.lam), jpoly(x, [1.0, -1.0])) * max(1.0, self.K)
        return self.phi_base(x), g, self.feats(x), jpoly(x, [1.0, -1.0]) * (math.log(self.c10) - self.K)

    def state(self, x, B=None):
        """phi, c1, c2 as jets (c1 only value and slope for the reduced method) and J."""
        l2 = self.lam ** 2
        if self.method == "three":
            u = self.net(jpoly(x, [0.0, 1.0])[..., None])
            return u[0], u[1], u[2]
        base, g, F, mb = B if B is not None else self.prep(x)
        u = self.net(F)
        phi = base + jmul(g, u[0])
        if self.method == "slotboom":
            return phi, mb + jmul(g, u[1]), None
        A = self.c10 + math.exp(-self.K) - l2 * phi[1, 0] ** 2
        J = l2 * phi[1, -1] ** 2 + A - 2.0
        return phi, A, J

    def terms(self, x=None, w=None, B=None):
        x = self.x if x is None else x
        w = self.w if w is None else w
        l2 = self.lam ** 2
        s = self.state(x, B)
        if self.method == "three":
            ph, c1, c2 = s
            r = [2 * l2 * ph[2] + c1[0] - c2[0]]
            for c, Z in ((c1, 1.0), (c2, -1.0)):
                r.append(c[2] + Z * (c[1] * ph[1] + c[0] * ph[2]))
            b = [ph[0, 0] + self.K, ph[0, -1], c1[0, 0] - self.c10, c1[0, -1] - 1, c2[0, -1] - 1,
                 c2[1, 0] - c2[0, 0] * ph[1, 0]]
            return r, b
        if self.method == "slotboom":
            ph, mu, _ = s
            c1, c2 = torch.exp(mu[0] - ph[0]), torch.exp(ph[0])
            J = self.flux(x, w, ph, mu)
            return [2 * l2 * ph[2] + c1 - c2, c1 * mu[1] + J], []
        ph, A, J = s
        return [2 * l2 * ph[2] + l2 * ph[1] ** 2 - 2 * torch.exp(ph[0]) - J * x + A], []

    def flux(self, x, w, ph, mu):
        return (math.log(self.c10) - self.K) / (w * torch.exp(ph[0] - mu[0])).sum()

    def loss(self):
        if self.F is None and self.method != "three":
            self.F = self.prep(self.x)
        r, b = self.terms(B=self.F)
        if self.method == "three":                 # manuscript's normalisation
            return sum((q * q)[1:-1].mean() for q in r) + sum(q * q for q in b) / 6
        return sum((self.w * q * q).sum() for q in r)

    @torch.no_grad()
    def evaluate(self):
        key = (self.lam, self.K, self.c10)
        if key not in _REF:
            m, p, c1, c2, J = solve_membrane(*key)
            x, w = grid(self.lam, 12000)
            P = m.interp_matrix(x)
            _REF[key] = (x, w, P @ p, P @ c1, P @ c2, float(np.median(J[m.interior()])))
        x, w, pr, c1r, c2r, Jr = _REF[key]
        X = torch.tensor(np.concatenate([[0.0], x, [1.0]])); W = torch.tensor(np.concatenate([[0.0], w, [0.0]]))
        s = self.state(X)
        l2 = self.lam ** 2
        if self.method == "three":
            ph, c1, c2 = s[0][0], s[1][0], s[2][0]
            Jx = -(s[1][1] + s[1][0] * s[0][1])
            J = float((W * Jx).sum()); jstd = float(((W * (Jx - J) ** 2).sum()) ** 0.5)
        elif self.method == "slotboom":
            ph, mu = s[0][0], s[1]
            c1, c2 = torch.exp(mu[0] - ph), torch.exp(ph)
            J = float(self.flux(X, W, s[0], mu)); Jx = -c1 * mu[1]
            jstd = float(((W * (Jx - J) ** 2).sum()) ** 0.5)
        else:
            ph, A, J = s[0][0], s[1], float(s[2]); jstd = 0.0
            c2 = torch.exp(ph); c1 = l2 * s[0][1] ** 2 - J * X + A - c2
        r, _ = self.terms(X, W, None)
        ph, c1, c2 = (v[1:-1].numpy() for v in (ph, c1, c2))
        rel = lambda a, b: float(np.sqrt((w * (a - b) ** 2).sum() / (w * b * b).sum()))
        ws, wv = np.exp(pr / 2), np.exp(np.clip(ph, -300, 50) / 2)
        out = dict(err_phi=rel(ph, pr), err_c1=rel(c1, c1r), err_c2=rel(c2, c2r), J=J, J_ref=Jr,
                   err_J=abs(J - Jr) / abs(Jr), J_std=jstd, cmin=float(min(c1.min(), c2.min())),
                   res=[float(torch.sqrt((W * q * q).sum())) for q in r],
                   werr=float(np.sqrt((w * (wv * (wv - ws)) ** 2).sum())))
        if self.method == "reduced":
            out["A"] = float(A)
        return out


def run(cfg):
    torch.set_default_dtype(torch.float64)
    t0 = time.perf_counter()
    K = cfg["K"]
    m = Membrane(cfg)
    hist = []

    def log(i, L):
        e = m.evaluate()
        hist.append([i, L, e["err_phi"], e["err_c1"], e["err_J"], time.perf_counter() - t0])

    ada, lb = cfg.get("adam", 3000), cfg.get("lbfgs", 5000)
    run_first_order(m.params, m.loss, ada, lr=1e-3, schedule="cosine", log=log, log_every=max(1, ada // 6))
    it = run_lbfgs(m.params, m.loss, max_iter=lb, chunk=500, rel=0.02, log=log, offset=ada, max_sec=cfg.get("max_sec", 1800))
    out = m.evaluate()
    out.update(loss=float(m.loss().detach()), lbfgs_iters=it, params=n_params(m.net), time=time.perf_counter() - t0)
    x = np.unique(np.concatenate([[0.0], np.geomspace(1e-2 * m.lam, 1, 300), np.linspace(0, 1, 200)]))
    with torch.no_grad():
        X = torch.tensor(x); s = m.state(X)
        prof = dict(x=x, phi=s[0][0].numpy())
        if m.method == "reduced":
            c2 = torch.exp(s[0][0]); prof.update(c2=c2.numpy(), c1=(m.lam ** 2 * s[0][1] ** 2 - s[2] * X + s[1] - c2).numpy())
        elif m.method == "slotboom":
            prof.update(c1=torch.exp(s[1][0] - s[0][0]).numpy(), c2=torch.exp(s[0][0]).numpy())
        else:
            prof.update(c1=s[1][0].numpy(), c2=s[2][0].numpy())
    return out, dict(history=np.array(hist), **prof)
