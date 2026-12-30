"""Staggered (MAC) finite-volume solver for electroosmotic flow over a heterogeneous wall.

Domain [0, L] x [0, H], wall potential zeta(x) = ZETA0 (1 + ALPHA cos(2 pi x/L)), periodic in x:
    lam^2 lap(phi) = sinh(phi),   div u = 0,   -grad p + lap(u) = lam^-2 sinh(phi) e_x,   u = 0 on the walls.
Written independently of src/reference.py; used only to verify it (compare_flow.py).
"""

import math
import time

import numpy as np
import scipy.sparse as sps
import scipy.sparse.linalg as spla

L = 2.0

H = 1.0

EPS = 1.0

MU = 1.0

EX = 1.0

ZETA0 = -2.0

ALPHA = 0.5


def zeta_np(x: np.ndarray) -> np.ndarray:
    return ZETA0 * (1.0 + ALPHA * np.cos(2.0 * np.pi * x / L))


def build_smooth_y_grid(Ny: int, lam: float):
    """Globally C-inf smooth symmetric tanh wall-clustered grid on [0, H]."""
    gamma = max(3.0, min(4.3, 0.5 * (-math.log(lam) + 1.5)))
    eta = np.linspace(0.0, 1.0, Ny + 1, dtype=np.float64)
    y_f = 0.5 * H * (1.0 + np.tanh(gamma * (2.0 * eta - 1.0)) / math.tanh(gamma))
    y_f[0] = 0.0
    y_f[-1] = H
    hy = np.diff(y_f)
    y_c = 0.5 * (y_f[:-1] + y_f[1:])
    return y_f, y_c, hy, gamma


def wall_2nd_order_coeffs(y0: float, y1: float):
    """
    2nd-order Lagrange derivative at y=0 using (0, u_w), (y0, u0), (y1, u1):
      du/dy|_{0} = cw*u_w + c0*u0 + c1*u1.
    """
    c0 = y1 / (y0 * (y1 - y0))
    c1 = -y0 / (y1 * (y1 - y0))
    cw = -(c0 + c1)
    return cw, c0, c1


def solve_mac_fvm_2d(lam: float, Nx: int, Ny: int) -> dict:
    """
    Independent 2D Staggered (MAC) FVM solver:
      Stage 1: Cell-centered 2D PB solved with sparse Newton (spsolve) to < 1e-12.
      Stage 2: Staggered MAC (u, v, p_eff) with zero-mean pressure Lagrange multiplier,
               solved directly via scipy.sparse.linalg.spsolve.
    """
    t0 = time.perf_counter()
    dx = L / Nx
    x_f = np.arange(Nx, dtype=np.float64) * dx  # periodic x faces [0, L)
    x_c = (np.arange(Nx, dtype=np.float64) + 0.5) * dx
    y_f, y_c, hy, gamma = build_smooth_y_grid(Ny, lam)

    cw_b, c0_b, c1_b = wall_2nd_order_coeffs(y_c[0], y_c[1])
    cw_t, c0_t, c1_t = wall_2nd_order_coeffs(H - y_c[-1], H - y_c[-2])
    dy_int = y_c[1:] - y_c[:-1]  # length Ny-1

    # --- Stage 1: Cell-Centered 2D Nonlinear Poisson-Boltzmann ---
    N_p = Nx * Ny
    ix = np.arange(Nx)[:, None]
    iy = np.arange(Ny)[None, :]
    idx = (ix * Ny + iy).ravel()

    rows, cols, vals = [], [], []
    idx_xp = (((ix + 1) % Nx) * Ny + iy).ravel()
    idx_xm = (((ix - 1) % Nx) * Ny + iy).ravel()
    inv_dx2 = 1.0 / (dx * dx)
    rows.extend([idx, idx, idx])
    cols.extend([idx, idx_xp, idx_xm])
    vals.extend([np.full(N_p, 2.0 * inv_dx2), np.full(N_p, -inv_dx2), np.full(N_p, -inv_dx2)])

    iy_in = np.arange(1, Ny - 1)[None, :]
    id_in = (ix * Ny + iy_in).ravel()
    id_in_m = (ix * Ny + (iy_in - 1)).ravel()
    id_in_p = (ix * Ny + (iy_in + 1)).ravel()
    hy_in = np.broadcast_to(hy[1:-1][None, :], (Nx, Ny - 2)).ravel()
    an = np.broadcast_to((1.0 / dy_int[1:])[None, :], (Nx, Ny - 2)).ravel() / hy_in
    as_ = np.broadcast_to((1.0 / dy_int[:-1])[None, :], (Nx, Ny - 2)).ravel() / hy_in
    rows.extend([id_in, id_in, id_in])
    cols.extend([id_in, id_in_p, id_in_m])
    vals.extend([an + as_, -an, -as_])

    id_0 = ix[:, 0] * Ny + 0
    id_1 = ix[:, 0] * Ny + 1
    hy0 = hy[0]
    an0 = 1.0 / (dy_int[0] * hy0)
    rows.extend([id_0, id_0, id_0])
    cols.extend([id_0, id_1, id_1])
    vals.extend([np.full(Nx, an0 + c0_b / hy0), np.full(Nx, -an0), np.full(Nx, c1_b / hy0)])

    id_m1 = ix[:, 0] * Ny + (Ny - 1)
    id_m2 = ix[:, 0] * Ny + (Ny - 2)
    hym = hy[-1]
    as_m = 1.0 / (dy_int[-1] * hym)
    rows.extend([id_m1, id_m1, id_m1])
    cols.extend([id_m1, id_m2, id_m2])
    vals.extend([np.full(Nx, as_m + c0_t / hym), np.full(Nx, -as_m), np.full(Nx, c1_t / hym)])

    # K_mat represents (-Lap) with Dirichlet homogeneous walls
    K_mat = sps.csr_matrix((np.concatenate(vals), (np.concatenate(rows), np.concatenate(cols))), shape=(N_p, N_p))

    zx_c = zeta_np(x_c)
    rhs_wall_phi = np.zeros(N_p, dtype=np.float64)
    rhs_wall_phi[id_0] = -(cw_b * zx_c) / hy0
    rhs_wall_phi[id_m1] = -(cw_t * zx_c) / hym

    # Initial guess: local DH base
    denom = 1.0 + math.exp(-H / lam)
    phi = np.outer(zx_c, (np.exp(-y_c / lam) + np.exp(-(H - y_c) / lam)) / denom).ravel()

    pb_res = float("inf")
    for _ in range(30):
        ph_c = np.clip(phi, -40.0, 40.0)
        R = (lam**2) * (K_mat.dot(phi) - rhs_wall_phi) + np.sinh(ph_c)
        pb_res = float(np.max(np.abs(R)))
        if pb_res < 1e-12:
            break
        J = (lam**2) * K_mat + sps.diags(np.cosh(ph_c), format="csr")
        dphi = spla.spsolve(J, -R)
        alpha = min(1.0, 2.0 / (float(np.max(np.abs(dphi))) + 1e-12))
        phi += alpha * dphi

    phi_c2d = phi.reshape(Nx, Ny)

    # --- Stage 2: Staggered MAC Stokes-EOF ---
    # Indexing: u (0..N_u-1), v (N_u..N_u+N_v-1), p (N_u+N_v..N_u+N_v+N_p-1)
    # Pin p[0, 0] = 0 on redundant continuity row p_id[0] (avoids dense Lagrange fill-in),
    # then enforce zero area-weighted mean p post-solve; div(u)=0 holds at (0,0) too by global sum = 0.
    N_u = Nx * Ny
    N_v = Nx * (Ny - 1)
    off_v = N_u
    off_p = N_u + N_v
    N_tot = off_p + N_p

    s_rows, s_cols, s_vals = [], [], []
    rhs_s = np.zeros(N_tot, dtype=np.float64)

    # 2a. u-momentum (volume-integrated: V_u = dx * hy[j]):
    # -mu * Lap(u) * V_u + (p_{i,j} - p_{i-1,j}) * hy[j] = -(eps*Ex/lam^2) * sinh(phi_face) * dx * hy[j]
    # Note K_mat rows are per unit volume, so multiply K_mat by diag(dx * hy)
    hy_full = np.broadcast_to(hy[None, :], (Nx, Ny)).ravel()
    Vu = dx * hy_full
    K_u = sps.diags(MU * Vu, format="csr") @ K_mat
    ku_coo = K_u.tocoo()
    s_rows.append(ku_coo.row)
    s_cols.append(ku_coo.col)
    s_vals.append(ku_coo.data)

    # Pressure gradient on u_{i,j} (between p_{i-1,j} and p_{i,j})
    u_id = idx
    p_right = off_p + idx
    p_left = off_p + (((ix - 1) % Nx) * Ny + iy).ravel()
    s_rows.extend([u_id, u_id])
    s_cols.extend([p_right, p_left])
    s_vals.extend([hy_full, -hy_full])

    # Exact body force at u-face (x_f[i], y_c[j])
    phi_uface = 0.5 * (phi_c2d + np.roll(phi_c2d, shift=1, axis=0)).ravel()
    rhs_s[:N_u] = -(EPS * EX / (lam**2)) * np.sinh(np.clip(phi_uface, -40.0, 40.0)) * Vu

    # 2b. v-momentum on interior horizontal faces m = 0..Ny-2 (y_f[m+1]), V_v = dx * dy_int[m]:
    # Faces of dual control volume [y_c[m], y_c[m+1]] coincide directly with y_c,
    # where v_{i,-1}=0 (wall y=0) and v_{i,Ny-1}=0 (wall y=H) sit cleanly half-cell from y_f!
    im = np.arange(Ny - 1)[None, :]
    v_id = off_v + (ix * (Ny - 1) + im).ravel()
    dy_v = np.broadcast_to(dy_int[None, :], (Nx, Ny - 1)).ravel()
    Vv = dx * dy_v

    v_xp = off_v + (((ix + 1) % Nx) * (Ny - 1) + im).ravel()
    v_xm = off_v + (((ix - 1) % Nx) * (Ny - 1) + im).ravel()
    vx_c = MU * dy_v / dx
    s_rows.extend([v_id, v_id, v_id])
    s_cols.extend([v_id, v_xp, v_xm])
    s_vals.extend([2.0 * vx_c, -vx_c, -vx_c])

    # Viscous y-fluxes on dual cell [y_c[m], y_c[m+1]] with hy[m] below, hy[m+1] above
    # At m=0, lower neighbor is v_wall=0 across hy[0]; at m=Ny-2, upper neighbor is v_wall=0 across hy[Ny-1].
    an_v = np.broadcast_to((MU * dx / hy[1:])[None, :], (Nx, Ny - 1)).ravel()
    as_v = np.broadcast_to((MU * dx / hy[:-1])[None, :], (Nx, Ny - 1)).ravel()
    s_rows.append(v_id)
    s_cols.append(v_id)
    s_vals.append(an_v + as_v)

    # Off-diagonals only when neighbor is interior v
    v_id_2d = off_v + (ix * (Ny - 1) + im)
    an_v_2d = np.broadcast_to((MU * dx / hy[1:])[None, :], (Nx, Ny - 1))
    as_v_2d = np.broadcast_to((MU * dx / hy[:-1])[None, :], (Nx, Ny - 1))

    s_rows.append(v_id_2d[:, :-1].ravel())
    s_cols.append((v_id_2d[:, :-1] + 1).ravel())
    s_vals.append((-an_v_2d[:, :-1]).ravel())

    s_rows.append(v_id_2d[:, 1:].ravel())
    s_cols.append((v_id_2d[:, 1:] - 1).ravel())
    s_vals.append((-as_v_2d[:, 1:]).ravel())

    # Pressure gradient on v_{i,m}: +dx * (p_{i,m+1} - p_{i,m})
    p_above = off_p + (ix * Ny + (im + 1)).ravel()
    p_below = off_p + (ix * Ny + im).ravel()
    s_rows.extend([v_id, v_id])
    s_cols.extend([p_above, p_below])
    s_vals.extend([np.full(N_v, dx), np.full(N_v, -dx)])

    # 2c. Continuity equation on cell (i, j): -div(u)*Vp + lam_p*Vp = 0 (symmetric saddle-point!)
    # (Using negative sign gives -h_y*(u_{i+1,j}-u_{i,j}) - dx*(v_{i,j}-v_{i,j-1}) = 0 -> exact transpose!)
    p_id = off_p + idx
    u_left = idx
    u_right = (((ix + 1) % Nx) * Ny + iy).ravel()
    s_rows.extend([p_id, p_id])
    s_cols.extend([u_right, u_left])
    s_vals.extend([-hy_full, hy_full])

    # v_top for j=0..Ny-2 and v_bot for j=1..Ny-1
    v_top_r = (off_p + ix * Ny + im).ravel()
    v_top_c = (off_v + ix * (Ny - 1) + im).ravel()
    v_bot_r = (off_p + ix * Ny + (im + 1)).ravel()
    v_bot_c = v_top_c
    s_rows.extend([v_top_r, v_bot_r])
    s_cols.extend([v_top_c, v_bot_c])
    s_vals.extend([np.full(N_v, -dx), np.full(N_v, dx)])

    # Pin p[0, 0] = 0 (replace continuity row off_p which is linearly dependent via sum div = 0)
    A_stokes = sps.csr_matrix((np.concatenate(s_vals), (np.concatenate(s_rows), np.concatenate(s_cols))), shape=(N_tot, N_tot)).tolil()
    A_stokes[off_p, :] = 0.0
    A_stokes[off_p, off_p] = 1.0
    rhs_s[off_p] = 0.0
    A_stokes = A_stokes.tocsr()
    sol = spla.spsolve(A_stokes, rhs_s)
    stokes_res = float(np.max(np.abs(A_stokes.dot(sol) - rhs_s)))

    u_face = sol[:N_u].reshape(Nx, Ny)
    v_face = sol[off_v:off_p].reshape(Nx, Ny - 1)
    p_cell = sol[off_p:].reshape(Nx, Ny)

    # Exact discrete divergence per unit area on all Nx*Ny cells
    v_all = np.zeros((Nx, Ny + 1), dtype=np.float64)
    v_all[:, 1:Ny] = v_face
    div_u = (np.roll(u_face, -1, axis=0) - u_face) / dx + (v_all[:, 1:] - v_all[:, :-1]) / hy[None, :]
    max_div = float(np.max(np.abs(div_u)))

    # 2nd-order cell-center averages for PINN comparison
    u_c2d = 0.5 * (u_face + np.roll(u_face, -1, axis=0))
    v_c2d = 0.5 * (v_all[:, :-1] + v_all[:, 1:])

    # Volume-weighted L2 norms across full Omega (area = L * H)
    w_cell = np.broadcast_to(dx * hy[None, :], (Nx, Ny))
    area = float(np.sum(w_cell))
    p_cell = p_cell - float(np.sum(w_cell * p_cell) / area)
    l2_phi = float(math.sqrt(np.sum(w_cell * (phi_c2d**2)) / area))
    l2_u = float(math.sqrt(np.sum(w_cell * (u_c2d**2)) / area))
    l2_v = float(math.sqrt(np.sum(w_cell * (v_c2d**2)) / area))
    max_v = float(np.max(np.abs(v_c2d)))

    return {
        "lam": lam,
        "Nx": Nx,
        "Ny": Ny,
        "gamma": gamma,
        "dx": dx,
        "dy_min": float(np.min(hy)),
        "x_c": x_c,
        "y_c": y_c,
        "x_f": x_f,
        "y_f": y_f,
        "hy": hy,
        "phi_c": phi_c2d,
        "u_c": u_c2d,
        "v_c": v_c2d,
        "p_c": p_cell,
        "pb_res": pb_res,
        "stokes_res": stokes_res,
        "max_div": max_div,
        "l2_phi": l2_phi,
        "l2_u": l2_u,
        "l2_v": l2_v,
        "max_v": max_v,
        "solve_time_sec": time.perf_counter() - t0,
    }
