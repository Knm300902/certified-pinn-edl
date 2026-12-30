"""Reference solutions that do not use any neural network or the authors' FD/FVM codes.

1D: Chebyshev spectral elements graded towards the wall, Newton iteration.
2D: Fourier (x) by Chebyshev spectral elements (y), Newton iteration for the potential and
    one scalar solve per Fourier mode for the Stokes flow.
"""

from __future__ import annotations

import numpy as np


def cheb(n):
    """Chebyshev points on [-1,1] (ascending) and differentiation matrix."""
    k = np.arange(n + 1)
    x = -np.cos(np.pi * k / n)
    c = np.ones(n + 1)
    c[0] = c[-1] = 2.0
    c *= (-1.0) ** k
    X = np.tile(x[:, None], (1, n + 1))
    dX = X - X.T
    D = np.outer(c, 1.0 / c) / (dX + np.eye(n + 1))
    D -= np.diag(D.sum(1))
    return x, D


def clenshaw_curtis(n):
    """Weights on the points of cheb(n)."""
    k = np.arange(n + 1)
    th = np.pi * k / n
    w = np.zeros(n + 1)
    for j in range(n + 1):
        s = 0.0
        for m in range(1, n // 2 + 1):
            b = 1.0 if 2 * m == n else 2.0
            s += b * np.cos(2 * m * th[j]) / (4 * m * m - 1)
        w[j] = (2.0 / n) * (1 - s)
    w[0] /= 2
    w[-1] /= 2
    return w


def graded_breaks(lam, length=1.0):
    b = [0.0]
    for m in (0.25, 0.75, 1.75, 3.5, 6.5, 11.0, 18.0, 28.0, 42.0, 80.0, 200.0, 600.0):
        if m * lam < 0.7 * length:
            b.append(m * lam)
    b.append(length)
    return np.array(b)


class SEM1D:
    """Collocation on spectral elements with C1 matching at the interfaces."""

    def __init__(self, breaks, n=20):
        self.breaks = np.asarray(breaks, float)
        self.n = n
        xr, D = cheb(n)
        wr = clenshaw_curtis(n)
        self.ne = len(breaks) - 1
        self.N = self.ne * (n + 1)
        self.x = np.zeros(self.N)
        self.w = np.zeros(self.N)
        self.D = np.zeros((self.N, self.N))
        self.bary = (-1.0) ** np.arange(n + 1)
        self.bary[0] *= 0.5
        self.bary[-1] *= 0.5
        self.xr = xr
        for e in range(self.ne):
            a, b = self.breaks[e], self.breaks[e + 1]
            s = slice(e * (n + 1), (e + 1) * (n + 1))
            self.x[s] = a + (b - a) * (xr + 1) / 2
            self.w[s] = wr * (b - a) / 2
            self.D[s, s] = D * 2 / (b - a)
        self.D2 = self.D @ self.D
        self.first = np.arange(self.ne) * (n + 1)
        self.last = self.first + n

    def interior(self):
        m = np.ones(self.N, bool)
        m[self.first] = False
        m[self.last] = False
        return np.where(m)[0]

    def add_matching(self, A, rhs, off=0, u=None):
        """Continuity of value and slope; rows = last of element e and first of e+1."""
        for e in range(self.ne - 1):
            i, j = self.last[e], self.first[e + 1]
            A[off + i, :] = 0
            A[off + j, :] = 0
            A[off + i, off + i] = 1
            A[off + i, off + j] = -1
            h = self.breaks[e + 1] - self.breaks[e]
            A[off + j, off : off + self.N] = h * (self.D[i] - self.D[j])
            rhs[off + i] = 0
            rhs[off + j] = 0

    def interp_matrix(self, xq):
        xq = np.asarray(xq, float)
        P = np.zeros((len(xq), self.N))
        el = np.clip(np.searchsorted(self.breaks, xq, side="right") - 1, 0, self.ne - 1)
        for e in range(self.ne):
            q = np.where(el == e)[0]
            if len(q) == 0:
                continue
            a, b = self.breaks[e], self.breaks[e + 1]
            t = 2 * (xq[q] - a) / (b - a) - 1
            d = t[:, None] - self.xr[None, :]
            ex = np.abs(d) < 1e-14
            d[ex] = 1.0
            c = self.bary / d
            r = c / c.sum(1, keepdims=True)
            hit = ex.any(1)
            r[hit] = ex[hit].astype(float)
            P[q, e * (self.n + 1) : (e + 1) * (self.n + 1)] = r
        return P


def grahame(h_int, S, lo=0.0, hi=60.0, sign=1.0):
    """Wall value phi0 with H(phi0) = S^2/2, H the integral of h from 0 (half space)."""
    from scipy.optimize import brentq

    f = lambda p: h_int(sign * p) - 0.5 * S * S
    while f(hi) < 0 and hi < 1e4:
        hi *= 2
    return sign * brentq(f, lo, hi, xtol=1e-14, rtol=1e-15)


REACTIONS = {
    # h, h', antiderivative H with H(0)=0
    "sym": (np.sinh, np.cosh, lambda p: np.cosh(p) - 1.0),
    "2to1": (
        lambda p: (np.exp(p) - np.exp(-2 * p)) / 3,
        lambda p: (np.exp(p) + 2 * np.exp(-2 * p)) / 3,
        lambda p: (np.exp(p) + 0.5 * np.exp(-2 * p) - 1.5) / 3,
    ),
}


def steric(nu):
    """Bikerman finite-size model: h = sinh/(1+nu(cosh-1)), nu = bulk packing fraction."""

    def h(p):
        return np.sinh(p) / (1 + nu * (np.cosh(p) - 1))

    def dh(p):
        c = np.cosh(p)
        return (c * (1 - nu) + nu) / (1 + nu * (c - 1)) ** 2

    def H(p):
        return np.log1p(nu * (np.cosh(p) - 1)) / nu

    return h, dh, H


def solve_1d(lam, K, reaction="sym", nu=0.0, n=20, tol=1e-13):
    """lam^2 phi'' = h(phi), phi'(0) = -K, phi(1) = 0."""
    h, dh, H = steric(nu) if reaction == "steric" else REACTIONS[reaction]
    S = lam * abs(K)
    sg = np.sign(K)
    m = SEM1D(graded_breaks(lam), n)
    p0 = grahame(H, S, sign=sg)
    phi = p0 * np.exp(-(S / abs(p0)) * m.x / lam) * (1 - m.x)
    I = m.interior()
    hist = []
    for it in range(60):
        A = np.zeros((m.N, m.N))
        R = np.zeros(m.N)
        A[I] = lam**2 * m.D2[I]
        A[I, I] -= dh(phi[I])
        R[I] = -(lam**2 * (m.D2[I] @ phi) - h(phi[I]))
        m.add_matching(A, R)
        for e in range(m.ne - 1):
            i, j = m.last[e], m.first[e + 1]
            R[i] = -(phi[i] - phi[j])
            R[j] = -(A[j] @ phi)
        A[0] = lam * m.D[0]
        R[0] = -lam * (m.D[0] @ phi + K)
        A[-1] = 0
        A[-1, -1] = 1
        R[-1] = -phi[-1]
        d = np.linalg.solve(A, R)
        phi = phi + d * min(1.0, 1.0 / max(1e-300, np.abs(d).max()))
        hist.append(np.abs(d).max())
        if hist[-1] < tol * max(1, np.abs(phi).max()) or (it > 6 and hist[-1] > 0.3 * hist[-2] and hist[-1] < 1e-9):
            break
    return m, phi


def gouy_chapman(x, lam, K):
    p0 = 2 * np.arcsinh(lam * K / 2)
    return 4 * np.arctanh(np.tanh(p0 / 4) * np.exp(-np.asarray(x) / lam))


def ref_on(lam, K, x, reaction="sym", nu=0.0):
    m, phi = solve_1d(lam, K, reaction, nu)
    return m.interp_matrix(x) @ phi


# ------------------------------------------------------------------ membrane
def solve_membrane(lam, K, c10=2.0, n=24, tol=1e-12, steps=None):
    """Steady 1D PNP with ion flux: phi(0)=-K, phi(1)=0, C1(0)=c10, C1(1)=C2(1)=1, J2=0.

    With J2=0, C2=exp(phi); write w=exp(phi/2).  Two exact first integrals reduce the system to
        4 lam^2 w'' = 2 w^3 + (J x - A) w,   w(0)=exp(-K/2), w(1)=1,
        A = c10 + w(0)^2 - 4 lam^2 (w'/w)^2|_0,   J = 4 lam^2 (w'/w)^2|_1 + A - 2.
    Solved here in the original variables (phi, q=C1-C2 eliminated) by Newton with
    continuation in K, so the reduced form is checked against the unreduced equations.
    Unknowns: phi, C1, C2, each on the spectral elements.  J1 = -(C1'+C1 phi') constant.
    """
    lam_eff = lam * np.exp(min(K, 8.0) / 8.0)
    br = sorted(
        set(
            [0.0, 1.0]
            + [m * lam for m in (0.05, 0.2, 0.5, 1, 1.75, 3, 5, 8, 12, 18, 28, 45, 80, 150, 300, 700) if m * lam < 0.75]
            + [1 - m * lam for m in (1, 3, 8) if m * lam < 0.2]
        )
    )
    m = SEM1D(np.array(br), n)
    N = m.N
    I = m.interior()
    # continuation in K starting from an electroneutral linear state
    Ks = np.unique(np.concatenate([np.arange(0.5, K, 0.5 if K <= 12 else 1.0), [K]]))
    phi = -Ks[0] * (1 - m.x)
    c2 = np.exp(phi)
    c1 = 1 + (c10 - 1) * (1 - m.x)
    U = np.concatenate([phi, c1, c2])
    for k in Ks:
        for it in range(80):
            phi, c1, c2 = U[:N], U[N : 2 * N], U[2 * N :]
            p1, d1, d2 = m.D @ phi, m.D @ c1, m.D @ c2
            pp = m.D2 @ phi
            A = np.zeros((3 * N, 3 * N))
            R = np.zeros(3 * N)
            A[I, :N] = 2 * lam**2 * m.D2[I]
            A[I, N + I] += 1
            A[I, 2 * N + I] -= 1
            R[I] = -(2 * lam**2 * pp[I] + c1[I] - c2[I])
            for o, c, dc, z in ((N, c1, d1, 1.0), (2 * N, c2, d2, -1.0)):
                Iu = o + I
                A[Iu, o : o + N] = m.D2[I] + z * (p1[I, None] * m.D[I])
                A[Iu, o + I] += z * pp[I]
                A[Iu, :N] += z * (dc[I, None] * m.D[I] + c[I, None] * m.D2[I])
                R[Iu] = -(m.D2[I] @ c + z * (dc[I] * p1[I] + c[I] * pp[I]))
            for f, o in ((phi, 0), (c1, N), (c2, 2 * N)):
                m.add_matching(A, R, off=o)
                for e in range(m.ne - 1):
                    i, j = o + m.last[e], o + m.first[e + 1]
                    R[i] = -(f[i - o] - f[j - o])
                    R[j] = -(A[j, o : o + N] @ f)

            def dirich(row, val, cur):
                A[row] = 0
                A[row, row] = 1
                R[row] = val - cur

            dirich(0, -k, phi[0])
            dirich(N - 1, 0.0, phi[-1])
            dirich(N, c10, c1[0])
            dirich(2 * N - 1, 1.0, c1[-1])
            r = 2 * N
            A[r] = 0
            A[r, 2 * N :] = m.D[0]
            A[r, 2 * N] -= p1[0]
            A[r, :N] = -c2[0] * m.D[0]
            R[r] = -(d2[0] - c2[0] * p1[0])
            dirich(3 * N - 1, 1.0, c2[-1])
            s = 1.0 / np.maximum(np.abs(A).max(1), 1e-300)
            d = np.linalg.solve(A * s[:, None], R * s)
            step = min(1.0, 1.5 / max(1e-300, np.abs(d[:N]).max()))
            U = U + step * d
            e = np.abs(d).max()
            if e < tol * max(1, k) or (it > 8 and e < 1e-8 and e > 0.3 * eo):
                break
            eo = e
    phi, c1, c2 = U[:N], U[N : 2 * N], U[2 * N :]
    J1 = -(m.D @ c1 + c1 * (m.D @ phi))
    return m, phi, c1, c2, J1


# ------------------------------------------------------------------ 2D heterogeneous EOF
def zeta_fun(x, z0=-2.0, a=0.5, L=2.0):
    return z0 * (1 + a * np.cos(2 * np.pi * x / L))


def solve_2d(lam, z0=-2.0, a=0.5, L=2.0, H=1.0, nx=48, n=16, tol=1e-12):
    """lam^2 lap(phi)=sinh(phi), phi=zeta(x) on both walls; Stokes flow with E=mu=eps=1.

    Half channel with symmetry at y=H/2; even cosine symmetry in x is used.
    Flow: stream function psi (u=psi_y, v=-psi_x), lap(lap psi) = d/dy lap(phi), hence
    psi_k'' - k^2 psi_k = phi_k' + B sinh(k(y-H/2)) per Fourier mode.
    """
    br = graded_breaks(lam, H / 2)
    m = SEM1D(br, n)
    Ny = m.N
    M = nx // 2 + 1  # cosine modes 0..nx/2
    kx = 2 * np.pi / L * np.arange(M)
    xj = L * np.arange(M) / nx  # points on the half period
    C = np.cos(np.outer(xj, kx))  # values = C @ modes
    Ci = np.linalg.inv(C)
    Lx = C @ np.diag(-(kx**2)) @ Ci  # d2/dx2 on half-period points
    zx = zeta_fun(xj, z0, a, L)
    s0 = np.maximum(np.abs(zx), 1e-12)
    phi = zx[:, None] * np.exp(-(2 * np.sinh(s0 / 2) / s0)[:, None] * m.x[None, :] / lam)
    I = m.interior()
    P = M * Ny
    idx = np.arange(P).reshape(M, Ny)
    import scipy.sparse as sp
    import scipy.sparse.linalg as spl

    # constant part
    A1 = np.zeros((Ny, Ny))
    A1[I] = lam**2 * m.D2[I]
    dummy = np.zeros(Ny)
    m.add_matching(A1, dummy)
    A1[0] = 0
    A1[0, 0] = 1
    A1[-1] = m.D[-1] * (H / 2)
    mask = np.zeros(Ny)
    mask[I] = 1
    base = sp.kron(sp.identity(M), sp.csr_matrix(A1)) + sp.kron(sp.csr_matrix(lam**2 * Lx), sp.diags(mask))
    base = base.tocsr()
    for it in range(40):
        f = phi.ravel()
        r = base @ f - np.tile(mask, M) * np.sinh(f)
        r = r.reshape(M, Ny)
        r[:, 0] = phi[:, 0] - zx
        J = base - sp.diags(np.tile(mask, M) * np.cosh(f))
        d = spl.spsolve(J.tocsc(), -r.ravel()).reshape(M, Ny)
        phi = phi + d * min(1.0, 1.0 / np.abs(d).max())
        e = np.abs(d).max()
        if e < tol or (it > 6 and e < 1e-9 and e > 0.3 * eo):
            break
        eo = e
    ph = Ci @ phi  # modes (M, Ny)
    zh = Ci @ zx
    uh = np.zeros_like(ph)
    vh = np.zeros_like(ph)  # u ~ cos, v ~ sin
    uh[0] = ph[0] - zh[0]
    yc = m.x - H / 2
    for q in range(1, M):
        k = kx[q]
        A = np.zeros((Ny + 1, Ny + 1))
        R = np.zeros(Ny + 1)
        T = np.zeros((Ny, Ny))
        T[I] = m.D2[I]
        T[I, I] -= k * k
        rr = np.zeros(Ny)
        m.add_matching(T, rr)
        A[:Ny, :Ny] = T
        A[I, Ny] = -np.sinh(k * yc[I]) / np.cosh(k * H / 2)
        R[I] = (m.D @ ph[q])[I]
        A[0] = 0
        A[0, 0] = 1
        R[0] = 0  # psi(0)=0
        A[Ny - 1] = 0
        A[Ny - 1, Ny - 1] = 1  # psi odd about the centre
        A[Ny, :Ny] = m.D[0]
        R[Ny] = 0  # psi'(0)=0
        s = 1 / np.abs(A).max(1)
        psi = np.linalg.solve(A * s[:, None], R * s)[:Ny]
        uh[q] = m.D @ psi
        vh[q] = k * psi  # v=-psi_x = k psi sin(kx)
    return {"m": m, "k": kx, "phi": ph, "u": uh, "v": vh, "L": L, "H": H, "lam": lam}


def eval_2d(sol, x, y):
    """Fields on the tensor grid x by y (full channel) by symmetry."""
    y = np.asarray(y, float)
    H = sol["H"]
    top = y > H / 2
    P = sol["m"].interp_matrix(np.where(top, H - y, y))
    c = np.cos(np.outer(x, sol["k"]))
    s = np.sin(np.outer(x, sol["k"]))
    sg = np.where(top, -1.0, 1.0)
    return c @ sol["phi"] @ P.T, c @ sol["u"] @ P.T, (s @ sol["v"] @ P.T) * sg
