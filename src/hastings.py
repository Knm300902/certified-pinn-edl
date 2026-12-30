"""Hastings-McLeod solution of Painleve II in the form needed at a current-carrying membrane.

psi(s) solves 2 psi'' + psi'^2 = exp(psi) - s,  psi ~ log s (s -> inf),  psi' ~ sqrt(-s) (s -> -inf).
With t = -s/4^(1/3): psi = 2 log(sqrt(2) 4^(1/6) q(t)),  q'' = 2 q^3 + t q,  q ~ Ai(t) (t -> inf).
psi(s) returns psi, psi', psi'' (relative accuracy about 1e-11).
"""

from __future__ import annotations

import numpy as np
from scipy.special import airye

from reference import SEM1D

C = 4 ** (1 / 3)
TL, TR = -12.0, 8.0


def _alg(t):
    """Algebraic expansion for t -> -inf: q and q'."""
    u = 1 / t**3
    c = [1, 1 / 8, -73 / 128, 10657 / 1024, -13912277 / 32768]
    p = sum(a * u**k for k, a in enumerate(c))
    dp = sum(-3 * k * a * u**k / t for k, a in enumerate(c))
    r = np.sqrt(-t / 2)
    return r * p, r * dp - p / (4 * r)


def _airy(t):
    a, da, _, _ = airye(t)  # scaled by exp(2/3 t^1.5)
    return np.log(a) - 2 / 3 * t**1.5, da / a  # log Ai, Ai'/Ai


def _solve():
    m = SEM1D(np.linspace(TL, TR, 21), 20)
    I = m.interior()
    t = m.x
    q = np.where(t < -1, np.sqrt(np.maximum(-t, 0.5) / 2), 0.7 * np.exp(-0.7 * np.maximum(t + 1, 0)))
    ql = _alg(TL)[0]
    qr = np.exp(_airy(TR)[0])
    for _ in range(60):
        A = np.zeros((m.N, m.N))
        R = np.zeros(m.N)
        A[I] = m.D2[I]
        A[I, I] -= 6 * q[I] ** 2 + t[I]
        R[I] = -(m.D2[I] @ q - 2 * q[I] ** 3 - t[I] * q[I])
        m.add_matching(A, R)
        R[m.last[:-1]] = q[m.first[1:]] - q[m.last[:-1]]
        j = m.first[1:]
        R[j] = -(A[j] @ q)
        A[0] = 0
        A[0, 0] = 1
        R[0] = ql - q[0]
        A[-1] = 0
        A[-1, -1] = 1
        R[-1] = qr - q[-1]
        d = np.linalg.solve(A, R)
        q = q + min(1, 0.5 / np.abs(d).max()) * d
        if np.abs(d).max() < 1e-13:
            break
    return m, q, m.D @ q


_S = None


def psi(s):
    global _S
    _S = _S or _solve()
    m, q, dq = _S
    s = np.asarray(s, float)
    t = -s / C
    L, G = np.empty_like(t), np.empty_like(t)  # log q, q'/q
    a = t < TL
    b = t > 6.0
    c = ~(a | b)
    if a.any():
        v, d = _alg(t[a])
        L[a], G[a] = np.log(v), d / v
    if b.any():
        L[b], G[b] = _airy(t[b])
    if c.any():
        P = m.interp_matrix(t[c])
        v, d = P @ q, P @ dq
        L[c], G[c] = np.log(v), d / v
    p = 2 * L + np.log(2 * C)
    p1 = -2 * G / C
    return p, p1, (np.exp(p) - s - p1**2) / 2


if __name__ == "__main__":
    s = np.linspace(-15, 40, 5501)
    p, p1, p2 = psi(s)
    h = s[1] - s[0]
    print(
        "fd slope",
        np.abs(np.gradient(p, h, edge_order=2) - p1)[3:-3].max(),
        "fd curvature",
        np.abs(np.gradient(p1, h, edge_order=2) - p2)[3:-3].max(),
    )
    m, q, dq = _solve()
    print("q(0)", m.interp_matrix(np.array([0.0])) @ q, "(0.367061552)")
    for t0 in (6.0, TL):
        for e in (-1e-9, 1e-9):
            print(t0, psi(np.array([-C * (t0 + e)])))
