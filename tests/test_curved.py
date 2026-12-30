"""Curved walls: derivatives, exact flux condition, geometry of the smooth trial function, reference solution."""

import numpy as np
import pytest
import torch

from curved import Curved
from ref_curved import Reference, Shape

SHAPES = [("circle", 1.0), ("ellipse", 0.5)]


def model(shape, b, arm, lam=0.05, S0=2.0):
    m = Curved(dict(shape=shape, b=b, lam=lam, S0=S0, seed=0, arm=arm, n=16))
    with torch.no_grad():
        for p in m.params:
            p.add_(0.3 * torch.randn_like(p))
    return m


def check_jet(f, a, c, tol=1e-4, h=1e-4):
    """f(a, c) -> (value, d_a, d_c, d_aa, d_cc), compared with central differences."""
    p = f(a, c)
    ap, am, cp, cm = f(a + h, c)[0], f(a - h, c)[0], f(a, c + h)[0], f(a, c - h)[0]
    d = [(ap - am) / 2 / h, (cp - cm) / 2 / h, (ap - 2 * p[0] + am) / h**2, (cp - 2 * p[0] + cm) / h**2]
    for i in range(4):
        assert np.abs(p[i + 1] - d[i]).max() < tol * np.abs(p[i + 1]).max(), f"derivative {i + 1}"


@pytest.mark.parametrize("shape,b", SHAPES)
@pytest.mark.parametrize("arm", ["layer", "soft"])
def test_conformal_arms(shape, b, arm):
    m = model(shape, b, arm)
    rng = np.random.default_rng(1)
    nu, mu = rng.uniform(0.1, 3, 200), m.sh.mu0 - rng.uniform(0, 4 * m.lam, 200)

    def f(a, c):
        return m.phi(m.basis(a, c)).detach().numpy()

    check_jet(f, mu, nu)
    if arm == "layer":  # exact flux condition
        w = np.full(200, m.sh.mu0)
        assert np.abs(m.lam * f(w, nu)[1] / np.sqrt(m.sh.J(w, nu)) - m.S(nu)).max() < 1e-12


@pytest.mark.parametrize("shape,b", SHAPES)
def test_smooth_arm(shape, b, monkeypatch):
    m = model(shape, b, "smooth")
    rng = np.random.default_rng(1)
    nu, mu0 = rng.uniform(0, np.pi, 300), m.sh.mu0
    x, y = m.sh.xy(mu0 - rng.uniform(0, 1, 300) * (4 * m.lam if shape == "circle" else mu0), nu)
    xw, yw = m.sh.xy(np.full(300, mu0), nu)
    MU, NU, _, w = m.grid(90, 100, "gauss")
    assert abs(w.sum() / (m.sh.area / 2) - 1) < 1e-10
    _, chi = m.smooth_fields(*m.sh.xy(MU, NU))
    assert float((1 + m.al * chi[0]).min()) > 0  # the extended wall charge keeps its sign inside

    monkeypatch.setattr(m.sh, "xy", lambda a, c: (a, c))  # evaluate at given x, y

    def f(a, c):
        return m.phi(m.basis(a, c)).detach().numpy()

    check_jet(f, x, y)
    n = np.stack([xw, yw / b**2])
    n /= np.hypot(*n)
    q = f(xw, yw)
    assert np.abs(m.lam * (q[1] * n[0] + q[2] * n[1]) - m.S(nu)).max() < 1e-12  # exact flux condition
    d, chi = (v.numpy() for v in m.smooth_fields(xw, yw))
    d = d * m.lam
    assert np.abs(d[0]).max() < 1e-14 and np.abs(d[1] * n[0] + d[2] * n[1] + 1).max() < 1e-12
    assert np.abs(chi[0] - xw).max() < 1e-14 and np.abs(chi[1] * n[0] + chi[2] * n[1]).max() < 1e-12


@pytest.mark.parametrize("shape,b", SHAPES)
@pytest.mark.parametrize("lam", [0.05, 0.01, 0.001])
def test_reference_charge_balance(shape, b, lam):
    """int sinh(phi) dA = lam int S ds."""
    m = Curved(dict(shape=shape, b=b, lam=lam, S0=5.0, seed=0, n=16))
    ref = Reference(m.sh, lam, m.S, p=20, M=44)
    MU, NU, _, w = m.grid(90, 100, "gauss")
    nu = (np.arange(400) + 0.5) * np.pi / 400
    rhs = lam * (m.S(nu) * np.sqrt(m.sh.J(np.full(400, m.sh.mu0), nu))).sum() * np.pi / 400
    assert abs((w * np.sinh(ref(MU, NU))).sum() / rhs - 1) < 1e-11


def test_reference_uniform_charge():
    """Circle with uniform charge against scipy's radial boundary-value solver."""
    from scipy.integrate import solve_bvp

    lam, S0 = 0.05, 5.0

    def rhs(r, y):
        return np.stack([y[1], np.sinh(y[0]) / lam**2 - y[1] / r])

    def bc(a, c):
        return np.array([a[1], c[1] - S0 / lam])

    r = 1 - np.geomspace(1e-4, 0.98, 400)[::-1]
    guess = S0 * np.exp(-(1 - r) / lam) * 0.5
    s = solve_bvp(rhs, bc, r, np.stack([guess, guess / lam]), tol=1e-10, max_nodes=200000)
    r = np.concatenate([[0.02], 1 - np.geomspace(1e-5, 0.97, 600)[::-1], [1.0]])
    s = solve_bvp(rhs, bc, r, np.stack([np.interp(r, s.x, v) for v in s.y]), tol=1e-10, max_nodes=200000)
    assert s.status == 0
    ref = Reference(Shape("circle"), lam, lambda nu: S0 + 0 * nu, p=20, M=8)
    q = np.linspace(0.3, 1, 500)
    assert np.abs(s.sol(q)[0] - ref(np.log(q), 0 * q)).max() < 1e-7
