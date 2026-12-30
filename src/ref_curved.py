"""Spectral reference for lam^2 Lap(phi) = sinh(phi) in a circular or elliptical cross-section.

Conformal coordinates (mu, nu), wall at mu = mu0:   lam^2 (phi_mumu + phi_nunu) = J sinh(phi).
  circle  : x + iy = exp(mu + i nu),        J = exp(2 mu),                      mu0 = 0
  ellipse : x + iy = c cosh(mu + i nu),     J = c^2 (sinh^2 mu + sin^2 nu),     mu0 = artanh(b/a)
Wall charge: lam dphi/dn = S(nu), S even in nu, so cosine modes are enough.
Chebyshev elements graded to the wall in mu, cosine collocation in nu, Newton iteration.
"""

from __future__ import annotations

import math

import numpy as np
import scipy.sparse as sp
import scipy.sparse.linalg as sla


class Shape:
    def __init__(self, name, b=1.0):
        self.name, self.a, self.b = name, 1.0, b
        if name == "ellipse":
            self.c = math.sqrt(1 - b * b)
            self.mu0 = math.atanh(b)
        else:
            self.mu0 = 0.0

    def J(self, mu, nu):
        if self.name == "circle":
            return np.exp(2 * mu) * np.ones_like(nu)
        return self.c**2 * (np.sinh(mu) ** 2 + np.sin(nu) ** 2)

    def xy(self, mu, nu):
        if self.name == "circle":
            return np.exp(mu) * np.cos(nu), np.exp(mu) * np.sin(nu)
        return self.c * np.cosh(mu) * np.cos(nu), self.c * np.sinh(mu) * np.sin(nu)

    def lo(self, lam):
        """Lower end of mu.  Circle: the hole r < 0.02 carries less than exp(-0.98/lam)."""
        return math.log(0.02) if self.name == "circle" else 0.0

    @property
    def area(self):
        return math.pi * self.a * self.b


def cheb(n):
    x = np.cos(np.pi * np.arange(n + 1) / n)[::-1]
    c = np.ones(n + 1)
    c[0] = c[-1] = 2
    c *= (-1.0) ** np.arange(n + 1)
    X = x[:, None] - x[None]
    D = np.outer(c, 1 / c) / (X + np.eye(n + 1))
    D -= np.diag(D.sum(1))
    w = np.array([1.0 if k == 0 else (0 if k % 2 else 2 / (1 - k * k)) for k in range(n + 1)])
    w[0] = 2.0
    T = np.cos(np.arange(n + 1)[:, None] * np.arccos(np.clip(x, -1, 1))[None])
    return x, D, np.linalg.solve(T, w)


def breaks(shape, lam):
    L = shape.mu0 - shape.lo(lam)
    d = np.array([0, 0.5, 1, 2, 3.5, 5.5, 8, 12, 18, 26, 40, 80, 160, 320, 640, 1280]) * lam / 1.0
    d = d[d < 0.8 * L]
    more = np.linspace(d[-1], L, max(2, int(np.ceil((L - d[-1]) / 0.35)) + 1))[1:]
    return shape.mu0 - np.concatenate([d, more])[::-1]


class Reference:
    def __init__(self, shape, lam, S, p=16, M=32):
        self.sh, self.lam, self.S = shape, lam, S
        self.br, self.p, self.M = breaks(shape, lam), p, M
        nu = np.pi * np.arange(M + 1) / M
        self.nu = nu
        k = np.arange(M + 1)
        C = np.cos(np.outer(nu, k))
        self.Ci = np.linalg.inv(C)
        D2n = C @ np.diag(-(k.astype(float) ** 2)) @ self.Ci
        x, D, w = cheb(p)
        self.x, self.bw = x, (-1.0) ** np.arange(p + 1)
        self.bw[[0, -1]] /= 2
        ne = len(self.br) - 1
        N = ne * p + 1
        self.N = N
        mu = np.zeros(N)
        A = sp.lil_matrix((N, N))
        I = np.zeros(N)
        jump = {}
        for e in range(ne):
            a, b = self.br[e], self.br[e + 1]
            h = (b - a) / 2
            ix = np.arange(e * p, (e + 1) * p + 1)
            mu[ix] = a + h * (x + 1)
            D2 = D @ D / h**2
            for i in range(1, p):
                A[ix[i], ix] = D2[i]
            row0, row1 = D[0] / h, D[-1] / h
            A[ix[0], ix] = A[ix[0], ix].toarray() - row0  # derivative jumps
            A[ix[-1], ix] = A[ix[-1], ix].toarray() + row1
        self.mu = mu
        inner = np.ones(N)
        inner[::p] = 0.0
        MU, NU = np.meshgrid(mu, nu, indexing="ij")
        J = shape.J(MU, NU)
        P = sp.diags(inner)
        l2 = lam**2
        Lin = l2 * (sp.kron(A.tocsr(), sp.eye(M + 1)) + sp.kron(P, D2n))
        rhs = np.zeros((N, M + 1))
        rhs[-1] = l2 * np.sqrt(shape.J(np.full(M + 1, shape.mu0), nu)) * S(nu) / lam
        Jr = (inner[:, None] * J).ravel()
        dist = np.sqrt(shape.J(np.full(M + 1, shape.mu0), nu))[None] * (shape.mu0 - mu[:, None])
        u = (2 * np.arcsinh(S(nu) / 2)[None] * np.exp(-dist / lam)).ravel()
        for it in range(40):
            F = Lin @ u - Jr * np.sinh(u) - rhs.ravel()
            du = sla.spsolve((Lin - sp.diags(Jr * np.cosh(u))).tocsc(), -F)
            du *= min(1.0, 2.0 / np.abs(du).max())
            u += du
            if np.abs(du).max() < 1e-12:
                break
        self.it = it
        self.u = u.reshape(N, M + 1)
        self.cf = self.u @ self.Ci.T  # cosine coefficients

    def __call__(self, mu, nu):
        """phi on arbitrary points (flat arrays)."""
        mu = np.asarray(mu, float)
        nu = np.asarray(nu, float)
        um, inv = np.unique(mu, return_inverse=True)
        e = np.clip(np.searchsorted(self.br, um, side="right") - 1, 0, len(self.br) - 2)
        a, b = self.br[e], self.br[e + 1]
        t = np.clip(2 * (um - a) / (b - a) - 1, -1, 1)
        d = t[:, None] - self.x[None]
        hit = np.abs(d) < 1e-14
        d[hit] = 1.0
        W = self.bw / d
        W[hit.any(1)] = 0
        W[hit] = 1.0
        W /= W.sum(1, keepdims=True)
        ix = e[:, None] * self.p + np.arange(self.p + 1)[None]
        cf = np.einsum("ij,ijk->ik", W, self.cf[ix])
        return (cf[inv] * np.cos(nu[:, None] * np.arange(self.M + 1))).sum(1)


if __name__ == "__main__":
    import time

    for name, b in (("circle", 1.0), ("ellipse", 0.5)):
        sh = Shape(name, b)
        for lam in (0.05, 0.01, 0.001):
            for S0 in (2.0, 5.0):
                S = lambda nu: S0 * (1 + 0.5 * np.cos(nu))
                t = time.time()
                A = Reference(sh, lam, S)
                t1 = time.time() - t
                B = Reference(sh, lam, S, p=20, M=44)
                r = np.random.default_rng(0)
                nu = r.uniform(0, np.pi, 4000)
                mu = np.maximum(sh.mu0 - r.exponential(3 * lam, 4000), sh.lo(lam))
                a_, b_ = A(mu, nu), B(mu, nu)
                print(
                    name,
                    lam,
                    S0,
                    "unknowns",
                    A.u.size,
                    "newton",
                    A.it,
                    f"{t1:.1f}s  max diff {np.abs(a_ - b_).max():.1e}  phi max {b_.max():.3f}",
                    flush=True,
                )
