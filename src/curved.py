"""E10, E10b: curved walls.  One-field network for lam^2 Lap(phi) = sinh(phi) in a circular or an
elliptical (semi-axes 1 and b) channel cross-section with the wall charge S0 (1 + alpha x) on the wall, x = cos(nu).

 arm 'smooth' (E10b, used in the paper): everything is a smooth function of x and y.  With q = 1 - x^2 - y^2/b^2 and
 g = |grad q|^2 + q^2/b^2 (positive in the closed cross-section)
    d = q / sqrt(g),   chi = x - q q_x / g,   E = exp(-d/lam),   S = S0 (1 + alpha chi).
 At the wall d = 0, dd/dn = -1, chi = x and dchi/dn = 0, so
    phi = S E + (phi_w - S + S A_theta(chi)) f3(E) + S (1-E)^2 E N_theta(E, E^2, E^3, E^5, d/(d+4 lam), chi, 2 chi^2-1)
 satisfies the flux condition exactly and is infinitely smooth in the closed cross-section, as Proposition 1 requires.

 The two older arms work in the conformal coordinates.  Arm 'layer' is NOT in H^2 for the ellipse: functions of
 (mu, nu) that are only even in mu have conical points at the foci, the residual grows like 1/distance there and its L2
 norm diverges logarithmically.  Its ellipse runs are kept as a record and are not used for any bound.

The conformal coordinates (mu, nu) of ref_curved.Shape turn the problem into
    lam^2 (phi_mumu + phi_nunu) = J sinh(phi),    lam dphi/dn = S(nu) on mu = mu0.
Functions of nu alone have zero normal derivative at the wall, so with
    E = exp(-d/lam),   d = distance-like coordinate with d = 0 and dd/dn = -1 at the wall,
 arm 'layer': phi = S E + (phi_w - S + S A_theta(nu)) f3(E) + S (1-E)^2 E N_theta,   phi_w = 2 arsinh(S/2)
satisfies the flux condition exactly.
 arm 'soft' : phi = network of (x, y), unit-weight penalty for the flux condition (usual one-field PINN).
"""

from __future__ import annotations

import math
import time

import numpy as np
import torch

from nets import JetMLP, jmul
from ref_curved import Reference, Shape
from train import run_first_order, run_lbfgs


def T(a):
    return torch.tensor(np.asarray(a, dtype=float))


def jfun(j, f, f1, f2):
    """Jet of f(j) for a jet j = (v, mu, nu, mumu, nunu); f, f1, f2 are values of f, f', f''."""
    return torch.stack([f, f1 * j[1], f1 * j[2], f1 * j[3] + f2 * j[1] ** 2, f1 * j[4] + f2 * j[2] ** 2])


class Curved:
    def __init__(self, c):
        self.c, self.lam = c, c["lam"]
        self.S0, self.al, self.arm = c["S0"], c.get("alpha", 0.5), c.get("arm", "layer")
        self.sh = Shape(c["shape"], c.get("b", 1.0))
        self.S = lambda nu: self.S0 * (1 + self.al * np.cos(nu))
        self.cart = self.arm == "smooth"  # derivatives with respect to x, y instead of mu, nu
        torch.manual_seed(c["seed"])
        w, d = c.get("width", 40), c.get("depth", 3)
        if self.arm != "soft":
            self.net = JetMLP(7, w, d, zero_out=True, n_first=2)
            self.amp = JetMLP(2, 20, 2, zero_out=True, n_first=2)
            self.params = list(self.net.parameters()) + list(self.amp.parameters())
        else:
            self.net = JetMLP(2, w, d, n_first=2)
            self.params = list(self.net.parameters())
        self.m0 = self.norm_S()
        self.set_points(c.get("n", 120))

    def norm_S(self):
        nu = (np.arange(400) + 0.5) * np.pi / 400
        return float((self.S(nu) ** 2 * np.sqrt(self.sh.J(np.full(400, self.sh.mu0), nu))).sum() * np.pi / 400)

    def grid(self, n, m, rule="mid"):
        """Tensor rule on (mu, nu) in [lo, mu0] x [0, pi], graded to the wall; weights are dA (upper half)."""
        L = self.sh.mu0 - self.sh.lo(self.lam)
        if rule == "mid":
            g = max(3.0, -math.log(self.lam / L) + 1.6)
            t = (np.arange(n) + 0.5) / n
            s, ws = L * np.sinh(g * t) / np.sinh(g), L * g * np.cosh(g * t) / np.sinh(g) / n
        else:  # composite Gauss rule, independent of the training points
            b = np.concatenate([[0], np.geomspace(0.05 * self.lam, L, n)])
            x, w = np.polynomial.legendre.leggauss(8)
            h = np.diff(b)
            s = (b[:-1, None] + h[:, None] * (x + 1) / 2).ravel()
            ws = (h[:, None] * w / 2).ravel()
        nu = (np.arange(m) + 0.5) * np.pi / m
        mu = self.sh.mu0 - s
        MU, NU = [q.ravel() for q in np.meshgrid(mu, nu, indexing="ij")]
        J = self.sh.J(MU, NU)
        w = (ws[:, None] * np.full(m, np.pi / m)[None]).ravel() * J
        if self.cart and self.sh.name == "circle":  # the disk r < 0.02 that the logarithmic coordinate leaves out
            x, wx = np.polynomial.legendre.leggauss(4)
            r, wr = 0.01 * (x + 1), 0.01 * wx
            R, N2 = [q.ravel() for q in np.meshgrid(r, nu, indexing="ij")]
            MU, NU, J = np.concatenate([MU, np.log(R)]), np.concatenate([NU, N2]), np.concatenate([J, R**2])
            w = np.concatenate([w, ((r * wr)[:, None] * np.full(m, np.pi / m)[None]).ravel()])
        return MU, NU, J, w

    def smooth_fields(self, x, y):
        """Jets (v, x, y, xx, yy) of d/lam and chi."""
        b2 = self.sh.b**2 if self.sh.name == "ellipse" else 1.0
        M = lambda a, b: jmul(a, b, 2)
        X, Y = T(x), T(y)
        o, z = torch.ones_like(X), torch.zeros_like(X)
        q = torch.stack([1 - X**2 - Y**2 / b2, -2 * X, -2 * Y / b2, -2 * o, -2 * o / b2])
        g = torch.stack([4 * (X**2 + Y**2 / b2**2), 8 * X, 8 * Y / b2**2, 8 * o, 8 * o / b2**2]) + M(q, q) / b2
        d = M(q, jfun(g, g[0] ** -0.5, -0.5 * g[0] ** -1.5, 0.75 * g[0] ** -2.5)) / self.lam
        jx = torch.stack([X, o, z, z, z])
        return d, jx + 2 * M(M(jx, q), jfun(g, 1 / g[0], -1 / g[0] ** 2, 2 / g[0] ** 3))

    def basis(self, MU, NU):
        l, sh = self.lam, self.sh
        z = np.zeros_like(MU)
        if self.arm == "soft":
            if sh.name == "circle":
                r = np.exp(MU)
                X = np.stack([r * np.cos(NU), r * np.cos(NU), -r * np.sin(NU), r * np.cos(NU), -r * np.cos(NU)])
                Y = np.stack([r * np.sin(NU), r * np.sin(NU), r * np.cos(NU), r * np.sin(NU), -r * np.sin(NU)])
            else:
                c = sh.c
                C, s_ = np.cosh(MU), np.sinh(MU)
                cn, sn = np.cos(NU), np.sin(NU)
                X = c * np.stack([C * cn, s_ * cn, -C * sn, C * cn, -C * cn])
                Y = c * np.stack([s_ * sn, C * sn, s_ * cn, s_ * sn, -s_ * sn])
            return torch.stack([T(X), T(Y)], -1)
        # d/lam and its derivatives
        if self.cart:
            D, chi = self.smooth_fields(*sh.xy(MU, NU))
        elif sh.name == "circle":
            D = np.stack([-MU, z - 1, z, z, z]) / l
        else:  # d = q(nu) p(mu), q = sqrt(J at the wall), p even in mu, p'(mu0) = -1
            a2, b2 = 1.0, sh.b**2
            Q = b2 * np.cos(NU) ** 2 + a2 * np.sin(NU) ** 2
            Q1, Q2 = (a2 - b2) * np.sin(2 * NU), 2 * (a2 - b2) * np.cos(2 * NU)
            q = np.sqrt(Q)
            q1 = Q1 / (2 * q)
            q2 = Q2 / (2 * q) - Q1**2 / (4 * q**3)
            p, p1, p2 = (sh.mu0**2 - MU**2) / (2 * sh.mu0), -MU / sh.mu0, z - 1 / sh.mu0
            D = np.stack([q * p, q * p1, q1 * p, q * p2, q2 * p]) / l
        D = D if self.cart else T(D)
        one = torch.zeros_like(D)
        one[0] = 1
        ex = lambda k: jfun(D, torch.exp(-k * D[0]), -k * torch.exp(-k * D[0]), k * k * torch.exp(-k * D[0]))
        E, E2, E3, E5 = ex(1), ex(2), ex(3), ex(5)
        Z = jfun(D, D[0] / (4 + D[0]), 4 / (4 + D[0]) ** 2, -8 / (4 + D[0]) ** 3)  # bounded stretched coordinate
        cn, sn = np.cos(NU), np.sin(NU)
        Cj = T(np.stack([cn, z, -sn, z, -cn]))
        C2 = T(np.stack([np.cos(2 * NU), z, -2 * np.sin(2 * NU), z, -4 * np.cos(2 * NU)]))
        if self.cart:
            Cj, C2 = chi, 2 * jmul(chi, chi, 2) - one
        S = self.S0 * (one + self.al * Cj)
        r = torch.sqrt(1 + S[0] ** 2 / 4)  # phi_w = 2 arsinh(S/2): derivative 1/r, second -S/(4 r^3)
        W = jfun(S, 2 * torch.asinh(S[0] / 2), 1 / r, -S[0] / (4 * r**3))
        f3 = 1.5 * E - 0.5 * E3
        M = lambda a, b: jmul(a, b, 2)
        q_ = one - E
        env = M(S, M(M(q_, q_), E))
        base = M(S, E) + M(W - S, f3)
        return base, M(S, f3), env, torch.stack([E, E2, E3, E5, Z, Cj, C2], -1), torch.stack([Cj, C2], -1)

    def phi(self, B):
        if self.arm == "soft":
            return self.net(B)[0]
        base, sf, env, F, G = B
        return base + jmul(sf, self.amp(G)[0], 2) + jmul(env, self.net(F)[0], 2)

    def set_points(self, n):
        self.n = n
        MU, NU, J, w = self.grid(n, self.c.get("m", max(24, n // 5)))
        self.B, self.J, self.w = self.basis(MU, NU), T(J), T(w / (self.lam * self.m0))
        if self.arm == "soft":
            nu = (np.arange(64) + 0.5) * np.pi / 64
            mu = np.full(64, self.sh.mu0)
            self.Bw = self.basis(mu, nu)
            self.Sw = T(self.S(nu))
            self.qw = T(np.sqrt(self.sh.J(mu, nu)))

    def res(self, p, J):
        if self.cart:
            return self.lam**2 * (p[3] + p[4]) - torch.sinh(p[0].clamp(-60, 60))
        return self.lam**2 * (p[3] + p[4]) / J - torch.sinh(p[0].clamp(-60, 60))

    def loss(self):
        r = self.res(self.phi(self.B), self.J)
        L = (self.w * r * r).sum()
        if self.arm == "soft":
            L = L + ((self.lam * self.phi(self.Bw)[1] / self.qw - self.Sw) ** 2).mean() / self.S0**2
        return L

    @torch.no_grad()
    def certificate(self, n=60, m=72):
        if getattr(self, "_k", None) != (n, m):
            self._k = (n, m)
            MU, NU, J, w = self.grid(n, m, "gauss")
            self.Be, self.Je, self.we = self.basis(MU, NU), T(J), T(w)
            if not hasattr(self, "ref"):
                self.ref = Reference(self.sh, self.lam, self.S, p=20, M=44)
            self.pe = T(self.ref(np.maximum(MU, self.sh.lo(self.lam)), NU))
            nw = (np.arange(400) + 0.5) * np.pi / 400
            mw = np.full(400, self.sh.mu0)
            self.Bn, self.pn = self.basis(mw, nw), T(self.ref(mw, nw))
            a, b = 1.0, self.sh.b if self.sh.name == "ellipse" else 1.0
            self.wn = T(a * b / (a * a + b * b) * self.sh.J(mw, nw) * np.pi / 400)  # torsion weight of the wall
            x, y = self.sh.xy(MU, NU)
            s2 = a * a * b * b / (a * a + b * b)
            l = self.lam  # flow-rate bound, eq. (curvedU)
            om = s2 / 2 * (1 - (x / a) ** 2 - (y / b) ** 2)
            cm = s2 / min(a, b)  # torsion function and max |grad|
            be = math.sqrt(1 + (l / (2 * cm)) ** 2) - l / (2 * cm)
            self.gw = T(1 + cm / (be * l) * np.exp(-be * om / (cm * l)))
        p = self.phi(self.Be)
        r = self.res(p, self.Je)
        e = p[0] - self.pe
        nrm = lambda f: float(torch.sqrt((self.we * f * f).sum()))
        eta, nv = nrm(r), nrm(p[0])
        A = self.sh.area / 2
        U = lambda q, qw: float(((self.we * q).sum() - (self.wn * qw).sum()) / A)  # mean axial velocity
        U0, U1 = U(self.pe, self.pn), U(p[0], self.phi(self.Bn)[0])
        bU = float((self.we * self.gw * r.abs()).sum()) / A
        soft = self.arm == "soft"
        return dict(
            eta=eta,
            bound_abs=eta,
            bound_rel=float("nan") if soft else (eta / (nv - eta) if nv > eta else float("inf")),
            err_abs=nrm(e),
            err_phi=nrm(e) / nrm(self.pe),
            linf_phi=float(e.abs().max() / self.pe.abs().max()),
            bound_inf=float(r.abs().max()),
            linf_abs=float(e.abs().max()),
            ref_phi=nrm(self.pe),
            U_ref=U0,
            U=U1,
            err_U=abs(U1 - U0) / abs(U0),
            bound_U=float("nan") if soft else bU,
            abs_U=abs(U1 - U0),
            err_wall=float((self.phi(self.Bn)[0] - self.pn).abs().max() / self.pn.abs().max()),
            dense_mean=eta**2 / (self.lam * self.m0),
        )

    @torch.no_grad()
    def refined(self, n=180, m=200, block=20000):
        """The certificate on a rule with twice the points in both directions, evaluated in blocks."""
        MU, NU, J, w = self.grid(n, m, "gauss")
        a, b = 1.0, self.sh.b if self.sh.name == "ellipse" else 1.0
        l = self.lam
        x, y = self.sh.xy(MU, NU)
        s2 = a * a * b * b / (a * a + b * b)
        om = s2 / 2 * (1 - x**2 - (y / b) ** 2)
        cm = s2 / min(a, b)
        be = math.sqrt(1 + (l / (2 * cm)) ** 2) - l / (2 * cm)
        G = 1 + cm / (be * l) * np.exp(-be * om / (cm * l))
        t = np.zeros(3)
        top = 0.0
        for i in range(0, len(MU), block):
            k = slice(i, i + block)
            p = self.phi(self.basis(MU[k], NU[k]))
            r = self.res(p, T(J[k])).numpy()
            t += [(w[k] * r * r).sum(), (w[k] * p[0].numpy() ** 2).sum(), (w[k] * G[k] * np.abs(r)).sum()]
            top = max(top, np.abs(r).max())
        eta, nv = math.sqrt(t[0]), math.sqrt(t[1])
        return dict(
            eta=eta, bound_rel=eta / (nv - eta) if nv > eta else float("inf"), bound_inf=float(top), bound_U=t[2] / (self.sh.area / 2)
        )


def run(cfg):
    torch.set_default_dtype(torch.float64)
    t0 = time.perf_counter()
    m = Curved(cfg)
    hist = []

    def log(i, L):
        c = m.certificate()
        hist.append([i, m.n, L, c["dense_mean"], c["err_phi"], c["bound_rel"], time.perf_counter() - t0])

    ada, lb = cfg.get("adam", 3000), cfg.get("lbfgs", 2000)
    run_first_order(m.params, m.loss, ada, lr=1e-3, schedule="cosine", log=log, log_every=max(1, ada // 5))
    tol, it, rounds, stall = cfg.get("tol", 1e-4), 0, 0, 0
    while rounds < 6:  # the same certified loop as in one dimension
        k = run_lbfgs(m.params, m.loss, max_iter=lb, chunk=250, rel=0.05, log=log, offset=ada + it)
        it += k
        rounds += 1
        c = m.certificate()
        L = float(m.loss().detach())
        if c["bound_rel"] <= tol:
            break
        if m.arm != "soft" and c["dense_mean"] > 2 * L and m.n < 640:
            m.set_points(2 * m.n)
            stall = 0
        else:
            stall += 1
            if stall >= 2:
                break
    fine = m.refined() if m.cart else None  # the certificate must not depend on the quadrature
    out = m.certificate(90, 100)
    if fine is not None:
        out.update(eta_fine=fine["eta"], bound_rel_fine=fine["bound_rel"], bound_inf_fine=fine["bound_inf"], bound_U_fine=fine["bound_U"])
        out["min_S"] = float(m.S0 * (1 + m.al * m.smooth_fields(*m.sh.xy(*m.grid(90, 100, "gauss")[:2]))[1][0]).min())
    out.update(
        loss=float(m.loss().detach()),
        n_final=m.n,
        rounds=rounds,
        lbfgs_iters=it,
        params=sum(p.numel() for p in m.params),
        time=time.perf_counter() - t0,
    )
    return out, dict(history=np.array(hist))


if __name__ == "__main__":
    import sys

    torch.set_num_threads(1)
    a = sys.argv
    cfg = dict(kind="curved", shape=a[1], b=float(a[2]), lam=float(a[3]), S0=float(a[4]), arm=a[5], seed=0)
    o, h = run(cfg)
    print(a[1:6], {k: (float(f"{v:.3g}") if isinstance(v, float) else v) for k, v in o.items()}, flush=True)
