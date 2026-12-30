"""Scharfetter-Gummel finite-volume solver (Newton) for the ion-selective wall, original variables.

Written independently of src/reference.py; used only to verify it (compare_membrane.py).
"""

import math

import numpy as np
import scipy.sparse as sps
import scipy.sparse.linalg as spla

C1_MEM = 2.0

C_BULK = 1.0

LX = 1.0


def bernoulli(z: np.ndarray) -> np.ndarray:
    res = np.zeros_like(z, dtype=np.float64)
    large_pos = z > 80.0
    res[large_pos] = 0.0
    large_neg = z < -80.0
    res[large_neg] = -z[large_neg]
    small = np.abs(z) < 1e-4
    if np.any(small):
        zm = z[small]
        res[small] = 1.0 - 0.5 * zm + (zm**2) / 12.0 - (zm**4) / 720.0
    mid = (~large_pos) & (~large_neg) & (~small)
    if np.any(mid):
        zm = z[mid]
        res[mid] = zm / np.expm1(zm)
    return res


def dbernoulli(z: np.ndarray) -> np.ndarray:
    res = np.zeros_like(z, dtype=np.float64)
    large_pos = z > 80.0
    res[large_pos] = 0.0
    large_neg = z < -80.0
    res[large_neg] = -1.0
    small = np.abs(z) < 1e-4
    if np.any(small):
        zm = z[small]
        res[small] = -0.5 + zm / 6.0 - (zm**3) / 180.0
    mid = (~large_pos) & (~large_neg) & (~small)
    if np.any(mid):
        zm = z[mid]
        exp_z = np.exp(zm)
        expm1_z = np.expm1(zm)
        res[mid] = (expm1_z - zm * exp_z) / (expm1_z**2)
    return res


class FDMMembraneSolver:
    """Conservative Scharfetter-Gummel FVM Newton solver with K-continuation (float64)."""

    def __init__(self, lam: float, K: float, N: int = 4001):
        self.eps = float(lam)
        self.K = float(K)
        self.N = int(N)
        xi = np.linspace(0.0, 1.0, self.N, dtype=np.float64)
        stretch = min(7.0, max(2.5, -np.log10(self.eps) * 1.8))
        self.x = (np.sinh(stretch * xi) / np.sinh(stretch)) * LX
        self.h = np.diff(self.x)
        self.hbar = 0.5 * (self.h[:-1] + self.h[1:])

    def _solve_single_K(self, cur_K: float, phi_init: np.ndarray, c1_init: np.ndarray, max_iter: int = 60, tol: float = 1e-10):
        N = self.N
        h = self.h
        hbar = self.hbar
        eps = self.eps

        phi = phi_init.copy()
        c1 = c1_init.copy()
        phi[0] = -cur_K
        phi[-1] = 0.0
        c1[0] = C1_MEM
        c1[-1] = C_BULK

        res_norm = np.inf
        j1_faces = np.zeros(N - 1, dtype=np.float64)
        for it in range(1, max_iter + 1):
            dphi = np.diff(phi)
            b_pos = bernoulli(dphi)
            b_neg = bernoulli(-dphi)
            j1_faces = -(b_neg * c1[1:] - b_pos * c1[:-1]) / h

            phi_mid = np.clip(phi[1:-1], -300.0, 50.0)
            d2phi = ((phi[2:] - phi[1:-1]) / h[1:] - (phi[1:-1] - phi[:-2]) / h[:-1]) / hbar
            res_phi = 2.0 * (eps**2) * d2phi + (c1[1:-1] - np.exp(phi_mid))
            res_c1 = (j1_faces[1:] - j1_faces[:-1]) / hbar
            res_norm = float(np.sqrt(np.mean(res_phi**2) + np.mean(res_c1**2)))
            if it >= 2 and res_norm < tol:
                return phi, c1, j1_faces, res_norm, it, True

            rhs = np.zeros(2 * N, dtype=np.float64)
            rhs[0] = -(phi[0] + cur_K)
            rhs[1] = -(c1[0] - C1_MEM)
            rhs[2 * N - 2] = -phi[-1]
            rhs[2 * N - 1] = -(c1[-1] - C_BULK)
            rhs[2 : 2 * N - 2 : 2] = -res_phi
            rhs[3 : 2 * N - 1 : 2] = -res_c1

            db_pos = dbernoulli(dphi)
            db_neg = dbernoulli(-dphi) * (-1.0)
            dj_dphi = (db_neg * (-1.0) * c1[1:] + db_pos * c1[:-1]) / h

            # Vectorized CSR triplet assembly for speed on N=4001
            idx = np.arange(1, N - 1)
            hm = h[:-1]
            hp = h[1:]
            hb = hbar

            rows = [np.array([0, 1, 2 * N - 2, 2 * N - 1])]
            cols = [np.array([0, 1, 2 * N - 2, 2 * N - 1])]
            data = [np.array([1.0, 1.0, 1.0, 1.0])]

            ip = 2 * idx
            ic = 2 * idx + 1

            # Poisson rows
            rows.extend([ip, ip, ip, ip])
            cols.extend([2 * (idx - 1), ip, 2 * (idx + 1), ic])
            data.extend(
                [
                    2.0 * (eps**2) / (hb * hm),
                    -2.0 * (eps**2) * (1.0 / hm + 1.0 / hp) / hb - np.exp(phi_mid),
                    2.0 * (eps**2) / (hb * hp),
                    np.ones_like(ip, dtype=np.float64),
                ]
            )

            # Nernst-Planck rows: dR/dC1
            rows.extend([ic, ic, ic])
            cols.extend([2 * (idx - 1) + 1, ic, 2 * (idx + 1) + 1])
            data.extend(
                [
                    -(1.0 / (hb * hm)) * b_pos[:-1],
                    (1.0 / hb) * (b_pos[1:] / hp + b_neg[:-1] / hm),
                    -(1.0 / (hb * hp)) * b_neg[1:],
                ]
            )

            # Nernst-Planck rows: dR/dphi
            dj_m = dj_dphi[:-1]
            dj_p = dj_dphi[1:]
            rows.extend([ic, ic, ic])
            cols.extend([2 * (idx - 1), ip, 2 * (idx + 1)])
            data.extend(
                [
                    (1.0 / hb) * dj_m,
                    -(1.0 / hb) * (dj_p + dj_m),
                    (1.0 / hb) * dj_p,
                ]
            )

            J_mat = sps.csr_matrix(
                (np.concatenate(data), (np.concatenate(rows), np.concatenate(cols))),
                shape=(2 * N, 2 * N),
            )
            delta_y = spla.spsolve(J_mat, rhs)
            d_phi = delta_y[0::2]
            d_c1 = delta_y[1::2]
            alpha = min(1.0, 2.0 / (float(np.max(np.abs(d_phi))) + 1e-12))
            phi += alpha * d_phi
            c1 = np.maximum(c1 + alpha * d_c1, 1e-15)
            if it >= 1 and float(np.max(np.abs(d_phi))) < 1e-10 and float(np.max(np.abs(d_c1))) < 1e-10 and res_norm < 1e-5:
                return phi, c1, j1_faces, res_norm, it + 1, True

        return phi, c1, j1_faces, res_norm, max_iter, (res_norm < 1e-5)

    def solve(self) -> dict:
        cur_K = min(1.0, self.K)
        phi = -cur_K * (1.0 - self.x / LX)
        c1 = C1_MEM * (1.0 - self.x / LX) + C_BULK * (self.x / LX)

        if self.K <= cur_K:
            k_steps = [self.K]
        else:
            step_size = 1.0 if self.eps <= 0.005 else 2.0
            n_steps = max(2, int(math.ceil((self.K - cur_K) / step_size)) + 1)
            k_steps = np.linspace(cur_K, self.K, n_steps)

        res_norm = np.inf
        ok = False
        j1_faces = np.zeros(self.N - 1, dtype=np.float64)
        for idx_s, k_val in enumerate(k_steps):
            is_last = idx_s == len(k_steps) - 1
            step_tol = 1e-8 if is_last else 1e-5
            step_iter = 80 if is_last else 30
            phi, c1, j1_faces, res_norm, _, ok = self._solve_single_K(float(k_val), phi, c1, max_iter=step_iter, tol=step_tol)
            if not ok and not is_last:
                # Subdivide this continuation step once if intermediate jump stalled
                prev_k = float(k_steps[idx_s - 1]) if idx_s > 0 else cur_K
                mid_k = 0.5 * (prev_k + float(k_val))
                phi, c1, j1_faces, res_norm, _, _ = self._solve_single_K(mid_k, phi, c1, max_iter=40, tol=1e-5)
                phi, c1, j1_faces, res_norm, _, ok = self._solve_single_K(float(k_val), phi, c1, max_iter=40, tol=step_tol)

        return {
            "success": bool(ok),
            "res_norm": float(res_norm),
            "x": self.x,
            "phi": phi,
            "c1": c1,
            "c2": np.exp(np.clip(phi, -300.0, 50.0)),
            "J1": float(np.mean(j1_faces)),
        }
