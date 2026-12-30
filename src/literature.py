"""E2b: two layer-adapted networks from the literature on the reduced one-field problem.

 'stretched' : after Hu et al., arXiv:2603.29249.  Three blocks of 50 sigmoid units with
               the inputs x, x/lam and (x-1)/lam (450 parameters), soft boundary conditions, 1500 points (500 uniform, 500 near
               each end), Levenberg-Marquardt until the loss is below 1e-15 or 2000 iterations.
               The flux condition is penalised as (lam phi'(0) + S)^2.
 'corrector' : after the singular-layer PINNs of Gie, Hong and Jung.  phi = N(x) - N(1) + c(x) with the
               linear corrector lam (K + N'(0)) (E - E(1)); N is a smooth tanh network of x.
               Trained like the present method (Adam, L-BFGS, 1000 graded points, same loss).
Both are evaluated with the same certificate; soft constraints enter through Theorem 1 (i).
"""

from __future__ import annotations

import math
import time

import numpy as np
import torch

from reference import ref_on
from threefield import eval_grid


def sig(a):
    s = 1 / (1 + np.exp(-np.clip(a, -700, 700)))
    s1 = s * (1 - s)
    s2 = s1 * (1 - 2 * s)
    s3 = s1 * (1 - 6 * s + 6 * s * s)
    return s, s1, s2, s3


class Stretched:
    """u = sum over three blocks of 50 units, each block with one of the inputs x, x/lam, (x-1)/lam."""

    def __init__(self, lam, S, seed, m=50):
        r = np.random.default_rng(seed)
        self.lam, self.S, self.n, self.r = lam, S, 3 * m, r
        self.t = r.uniform(-1, 1, 9 * m)
        self.sc = np.repeat([1.0, 1 / lam, 1 / lam], m)
        self.sh = np.repeat([0.0, 0.0, -1 / lam], m)
        self.dz = lam * self.sc  # lam d/dx of the input

    def field(self, x, t=None):
        w, b, c = (self.t if t is None else t).reshape(3, self.n)
        z = x[:, None] * self.sc + self.sh
        s = w * self.dz
        g = sig(z * w + b)
        return z, s, c, g, g[0] @ c, g[1] @ (c * s), g[2] @ (c * s * s)  # u, lam u', lam^2 u''

    def resjac(self, t, x, w, jac=True):
        z, s, c, g, u, du, ddu = self.field(x, t)
        cl = np.clip(u, -300, 300)
        A, B = self.field(np.array([0.0]), t), self.field(np.array([1.0]), t)
        r = np.concatenate([w * (ddu - np.sinh(cl)), A[5] + self.S, B[4]])
        if not jac:
            return r, None

        def rows(z, g, k0, k1, k2):  # d(k0 u + k1 lam u' + k2 lam^2 u'')/d(w, b, c)
            jc = k0 * g[0] + k1 * s * g[1] + k2 * s * s * g[2]
            jb = c * (k0 * g[1] + k1 * s * g[2] + k2 * s * s * g[3])
            return np.concatenate([z * jb + self.dz * c * (k1 * g[1] + 2 * k2 * s * g[2]), jb, jc], 1)

        J = np.concatenate(
            [w[:, None] * rows(z, g, -np.cosh(cl)[:, None], 0.0, 1.0), rows(A[0], A[3], 0.0, 1.0, 0.0), rows(B[0], B[3], 1.0, 0.0, 0.0)]
        )
        return r, J

    def train(self, n=500, iters=2000, tol=1e-15, max_sec=900):
        r, lam = self.r, self.lam
        near = lambda k: np.abs(r.normal(0, 3 * lam, k)) % 1.0
        x = np.concatenate([r.uniform(0, 1, n), near(n), 1 - near(n)])
        w = np.full(len(x), 1 / math.sqrt(len(x)))
        R, J = self.resjac(self.t, x, w)
        f = R @ R
        mu = 1.0
        t0 = time.time()
        k = 0
        for k in range(iters):
            H = J.T @ J
            gr = J.T @ R
            ok = False
            for _ in range(12):
                try:
                    p = np.linalg.solve(H + mu * np.eye(len(gr)), -gr)
                except np.linalg.LinAlgError:
                    mu *= 4
                    continue
                with np.errstate(over="ignore", invalid="ignore"):
                    Rn, _ = self.resjac(self.t + p, x, w, False)
                    fn = Rn @ Rn
                if np.isfinite(fn) and fn < f:
                    ok = True
                    break
                mu *= 4
            if not ok:
                break
            self.t = self.t + p
            mu = max(mu / 3, 1e-14)
            R, J = self.resjac(self.t, x, w)
            f = fn
            if f < tol or time.time() - t0 > max_sec:
                break
        return f, k + 1


def corrector(cfg):
    from nets import JetMLP, jexp, jpoly
    from reduced1d import colloc
    from train import run_first_order, run_lbfgs

    lam, K = cfg["lam"], cfg["K"]
    S = lam * K
    torch.manual_seed(cfg["seed"])
    net = JetMLP(1, 40, 3)
    ps = list(net.parameters())
    x, w = colloc(lam, 1000)
    x, w = torch.tensor(x), torch.tensor(w / (lam * S * S))

    def phi(x):
        X = torch.cat([x, torch.tensor([0.0, 1.0])])
        u = net(jpoly(X, [0.0, 1.0])[..., None])[0]
        E = jexp(None, x, -1 / lam)
        one = jpoly(x, [1.0])
        return u[:, :-2] - one * u[0, -1] + lam * (K + u[1, -2]) * (E - one * math.exp(-1 / lam))

    def loss():
        p = phi(x)
        r = lam**2 * p[2] - torch.sinh(p[0])
        return (w * r * r).sum()

    run_first_order(ps, loss, cfg.get("adam", 3000), lr=1e-3, schedule="cosine")
    run_lbfgs(ps, loss, max_iter=cfg.get("lbfgs", 5000), chunk=250, rel=0.02)
    return phi, float(loss().detach())


def run(cfg):
    torch.set_default_dtype(torch.float64)
    t0 = time.perf_counter()
    lam, K = cfg["lam"], cfg["K"]
    S = lam * K
    xe, we = eval_grid(lam, sub=48)
    ref = ref_on(lam, K, xe)
    nrm = lambda f: math.sqrt(float((we * f * f).sum()))
    if cfg["method"] == "stretched":
        m = Stretched(lam, S, cfg["seed"])
        L, it = m.train(iters=cfg.get("lbfgs", 2000))
        q = m.field(xe)
        u, r = q[4], q[6] - np.sinh(np.clip(q[4], -300, 300))
        b0 = (m.field(np.array([0.0]))[5][0] + S) / lam
        b1 = m.field(np.array([1.0]))[4][0]
    else:
        phi, L = corrector(cfg)
        it = 0
        b0 = b1 = 0.0
        with torch.no_grad():
            p = phi(torch.tensor(xe)).numpy()
        u, r = p[0], lam**2 * p[2] - np.sinh(np.clip(p[0], -300, 300))
    B = nrm(r) + lam**1.5 * abs(b0) / math.sqrt(2) + math.sqrt(lam) * abs(b1)
    nv = nrm(u)
    return dict(
        err_phi=nrm(u - ref) / nrm(ref),
        bound_rel=B / (nv - B) if nv > B else math.inf,
        eta=nrm(r),
        b0=b0,
        b1=b1,
        loss=L,
        iters=it,
        time=time.perf_counter() - t0,
    ), dict(x=xe[::16], phi=u[::16])
