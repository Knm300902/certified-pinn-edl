"""Design chart for electroosmosis in a slit, computed from one trained parametric network (E8).

    python src/design.py [--train]      writes results/design/{net.pt, design.json, chart.csv}

Slit of full width 2 L0 with charged walls, x = distance from the wall / L0, axial field E.
Stokes flow gives u = (phi - phi(0)) eps V_T E / mu, so the mean velocity in these units is
    U = int_0^1 (phi(0) - phi) dx   and
    |U_theta - U| <= int_0^1 [exp(-sqrt(m) x/lam)/(lam sqrt(m)) + 1/m] |r| dx.
Inverse use: the wall charge that produces a measured U, by Newton with the network gradient.
"""

from __future__ import annotations

import csv
import json
import math
import sys
import time
from pathlib import Path

import numpy as np
import torch

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
from param1d import Param1D, dh, h, wall_potential
from reference import ref_on
from threefield import eval_grid
from train import run_first_order, run_lbfgs

OUT = HERE.parent / "results" / "design"
# water, 300 K
EPS, R, T, F, NA = 80 * 8.8541878128e-12, 8.314462618, 300.0, 96485.33212, 6.02214076e23
VT = R * T / F
debye = lambda c: math.sqrt(EPS * R * T / (2 * F * F * c))  # c in mol/m^3


def train(cfg, log=print):
    m = Param1D(cfg)
    cur = {}
    t = time.perf_counter()

    def resample(i):
        cur["B"] = m.batch(48, 64)

    run_first_order(
        m.params,
        lambda: m.loss(cur["B"]),
        cfg.get("adam", 20000),
        lr=2e-3,
        schedule="cosine",
        weight_hook=resample,
        log=lambda i, L: log(f"{i} {L:.3e} {time.perf_counter() - t:.0f}s"),
        log_every=2000,
        best=False,
    )
    B = m.batch(256, 64)
    run_lbfgs(
        m.params,
        lambda: m.loss(B),
        max_iter=cfg.get("lbfgs", 3000),
        chunk=250,
        rel=0.01,
        log=lambda i, L: log(f"{i} {L:.3e} {time.perf_counter() - t:.0f}s"),
        offset=20000,
    )
    return m, time.perf_counter() - t


def query(m, S, nu, lam, grad=False):
    """U, its certified error, dU/dS (optional)."""
    x, w = eval_grid(lam, sub=6, q=10)
    x, w = np.concatenate([[0.0], x]), np.concatenate([[0.0], w])
    f = lambda s: _U(m, x, w, s, nu, lam)
    if grad:  # central difference of a smooth, noise-free function
        d = 1e-5 * S
        return *f(S), (f(S + d)[0] - f(S - d)[0]) / (2 * d)
    return f(S)


def _U(m, x, w, S, nu, lam):
    with torch.no_grad():
        G = m.basis(x[None], np.array([[S]]), np.array([[nu]]), np.array([[lam]]), w[None])
        p = m.phi(G)
        r = (lam**2 * p[2] - h(p[0], G["nu"])).numpy()
        v = p[0].numpy()
        top = max(float(np.abs(v).max()), float(wall_potential(torch.tensor(S), torch.tensor(nu))))
        mm = min(1.0, float(dh(torch.linspace(0, top, 2001), torch.tensor(nu)).min()))
    k = math.sqrt(mm)  # comparison with the Green function of -lam^2 w'' + m w
    return v[0] - float(w @ v), float(w @ (np.abs(r) * (np.exp(-k * x / lam) / (lam * k) + 1 / mm)))


def exact_U(S, nu, lam):
    x, w = eval_grid(lam, sub=12, q=12)
    p = ref_on(lam, S / lam, np.concatenate([[0.0], x]), "steric" if nu > 1e-9 else "sym", nu)
    return p[0] - w @ p[1:]


def main():
    torch.set_default_dtype(torch.float64)
    torch.set_num_threads(1)
    OUT.mkdir(parents=True, exist_ok=True)
    cfg = dict(kind="param1d", seed=0, width=64)
    f = OUT / "net.pt"
    if "--train" in sys.argv or not f.exists():
        m, tt = train(cfg, lambda s: print(s, flush=True))
        torch.save(dict(state=[p.detach() for p in m.params], time=tt), f)
    m = Param1D(cfg)
    s = torch.load(f, weights_only=True)
    with torch.no_grad():
        for p, q in zip(m.params, s["state"]):
            p.copy_(q)
    L0, a = 0.75e-6, 0.6e-9  # half width, hydrated ion diameter
    rows, tq = [], []
    for c in (1.0, 10.0, 100.0):
        lD = debye(c)
        lam = lD / L0
        nu = 2 * a**3 * c * NA
        for S in np.geomspace(0.2, 5.0, 25):
            t = time.perf_counter()
            U, b = query(m, float(S), nu, lam)
            tq.append(time.perf_counter() - t)
            Ue = exact_U(float(S), nu, lam)
            rows.append(
                dict(
                    C0_mM=c,
                    lam=lam,
                    nu=nu,
                    S=S,
                    sigma_mC_m2=1e3 * S * EPS * VT / lD,
                    U=U,
                    bound=b,
                    U_ref=Ue,
                    mobility_1e8=U * EPS * VT / 0.85e-3 * 1e8,
                )
            )
    with open(OUT / "chart.csv", "w", newline="") as g:
        k = csv.DictWriter(g, rows[0])
        k.writeheader()
        k.writerows(rows)
    err = np.array([abs(r["U"] - r["U_ref"]) / r["U_ref"] for r in rows])
    bd = np.array([r["bound"] / (r["U"] - r["bound"]) for r in rows])
    # inverse problem: 200 random conditions, exact U is the "measurement"
    rng = np.random.default_rng(7)
    inv = []
    t = time.perf_counter()
    tin = 0.0
    for _ in range(200):
        S = math.exp(rng.uniform(math.log(0.25), math.log(4.5)))
        nu = rng.uniform(0, 0.2)
        lam = math.exp(rng.uniform(math.log(1e-3), math.log(5e-2)))
        U = exact_U(S, nu, lam)
        t1 = time.perf_counter()
        z = 1.0
        for it in range(20):
            Uz, b, d = query(m, z, nu, lam, grad=True)
            dz = (U - Uz) / d
            z = min(5.0, max(0.2, z + dz))
            if abs(dz) < 1e-9 * z:
                break
        tin += time.perf_counter() - t1
        inv.append((abs(z - S) / S, b / d / z, it + 1))
    inv = np.array(inv)
    out = dict(
        train_time=s["time"],
        err_max=err.max(),
        err_med=np.median(err),
        bound_max=bd.max(),
        violations=int((err > bd).sum()),
        t_query=float(np.median(tq)),
        inv_med=float(np.median(inv[:, 0])),
        inv_max=float(inv[:, 0].max()),
        inv_bound_max=float(inv[:, 1].max()),
        inv_bound_med=float(np.median(inv[:, 1])),
        inv_viol=int((inv[:, 0] > inv[:, 1]).sum()),
        inv_iter=float(inv[:, 2].max()),
        t_inverse=tin / 200,
    )
    (OUT / "design.json").write_text(json.dumps(out, indent=1, default=float))
    print(json.dumps(out, indent=1, default=float))


if __name__ == "__main__":
    main()
