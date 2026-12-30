"""Fast checks of the building blocks"""

import math

import numpy as np
import torch

import flow2d
import membrane
import reduced1d
import reference as R
import threefield
from nets import JetMLP


def g(f, x):
    return torch.autograd.grad(f.sum(), x, create_graph=True)[0]


def close(a, b, tol, msg):
    d = float((a - b).abs().max() / (1e-30 + b.abs().max()))
    print(f"{'ok  ' if d < tol else 'FAIL'} {msg}: {d:.1e}")
    assert d < tol, msg


def test_jets_1d():
    torch.manual_seed(0)
    x = torch.linspace(0, 1, 33).requires_grad_(True)
    net = JetMLP(1, 20, 5, n_nets=3)
    j = net(torch.stack([x, torch.ones_like(x), torch.zeros_like(x)])[..., None])
    u = net(x[None, :, None])[:, 0]
    for k in range(3):
        d = g(u[k], x)
        close(j[k, 1], d, 1e-11, f"network {k} first derivative")
        close(j[k, 2], g(d, x), 1e-10, f"network {k} second derivative")


def test_reverse_pass():
    torch.manual_seed(1)
    for C, d in ((1, 1), (2, 1), (3, 1), (5, 2)):
        n = JetMLP(3, 17, 4, n_nets=2, n_first=d)
        j, c = torch.randn(C, 31, 3), torch.randn(2, C, 31)
        f = lambda a: (a * c).sum() + (a**2).sum()
        ga = torch.autograd.grad(f(n(j)), list(n.parameters()))
        gb = torch.autograd.grad(f(n._plain(j[None].expand(2, -1, -1, -1))), list(n.parameters()))
        close(torch.cat([a.ravel() for a in ga]), torch.cat([b.ravel() for b in gb]), 1e-13, f"hand-written reverse pass, {C} channels")


def _fd(fun, x, tol, msg):
    """fun(x) -> (3, n) jets; derivatives compared with reverse mode through the value."""
    x = x.clone().requires_grad_(True)
    j = fun(x)
    d = g(j[0], x)
    close(j[1], d, tol, msg + " d1")
    close(j[2], g(d, x), 10 * tol, msg + " d2")


def test_trial_spaces():
    x = torch.tensor(np.geomspace(1e-4, 0.999, 60))
    for ver in ("v1", "v2"):
        for rx in ("sym", "2to1"):
            m = reduced1d.Reduced1D(dict(lam=0.02, K=50.0, seed=1, ver=ver, reaction=rx, n=50))
            with torch.no_grad():
                m.net.W[-1].normal_()
                m.a.fill_(0.3)
            _fd(lambda t: m.phi(m.basis(t)), x, 1e-9, f"reduced {ver} {rx}")
            e = m.phi(m.basis(torch.tensor([0.0, 1.0])))
            assert abs(float(e[1, 0]) + 50) < 1e-9 and abs(float(e[0, 1])) < 1e-12, "exact boundary conditions"
    for base in ("matched", "linear"):
        m = membrane.Membrane(dict(lam=0.02, K=5.0, seed=1, method="reduced", base=base, n=50))
        with torch.no_grad():
            m.net.W[-1].normal_()
        _fd(lambda t: m.state(t)[0], x, 1e-9, f"membrane {base}")
        e = m.state(torch.tensor([0.0, 1.0]))[0]
        assert abs(float(e[0, 0]) + 5) < 1e-10 and abs(float(e[0, 1])) < 1e-10
    for bc in ("poly", "layer"):
        for form in ("pnp", "pb"):
            m = threefield.ThreeField(dict(form=form, bc=bc, pts="uniform", lam=0.02, K=5.0, seed=1))
            _fd(lambda t: m.fields(t)[0], x, 1e-8, f"threefield {form} {bc}")
            ph, cs = m.fields(torch.tensor([0.0, 1.0]))
            assert abs(float(ph[1, 0]) + 5) < 1e-9 and abs(float(ph[0, 1])) < 1e-12
            for c, Z in zip(cs, (1, -1)):
                assert abs(float(c[1, 0] + Z * c[0, 0] * ph[1, 0])) < 1e-9 and abs(float(c[0, 1]) - 1) < 1e-12


def test_flow_jets():
    m = flow2d.Flow2D(dict(lam=0.05, pot="layer", vel="split", seed=1, nx=4, ny=12))
    with torch.no_grad():
        m.np.W[-1].normal_()
    X, Y = m.X.clone().requires_grad_(True), m.Y.clone().requires_grad_(True)
    G = m.geometry(X, Y)
    p = m.phi(G)
    f = m.flow(G, p)
    for nm, q in zip(("phi", "u", "v", "p"), (p, *f)):
        a, b = g(q[0], X), g(q[0], Y)
        for k, r in ((1, a), (2, b), (3, g(a, X)), (4, g(b, Y))):
            close(q[k], r, 1e-9, f"2D {nm} channel {k}")


def test_references():
    x = np.linspace(0, 1, 501)
    for lam, K in ((1e-2, 2.0), (1e-3, 5e3)):
        a, b = R.ref_on(lam, K, x), R.gouy_chapman(x, lam, K)
        close(torch.tensor(a), torch.tensor(b), 1e-10, f"1D reference against Gouy-Chapman lam={lam} K={K}")
    m, p, c1, c2, J = R.solve_membrane(0.02, 5.0)
    l2 = 0.02**2
    s = m.D @ p
    A = 2 + math.exp(-5) - l2 * s[0] ** 2
    Jr = l2 * s[-1] ** 2 + A - 2
    I = m.interior()
    r = 2 * l2 * (m.D2 @ p) + l2 * s**2 - 2 * np.exp(p) - Jr * m.x + A
    print("membrane: exact reduction residual %.1e, flux %.8f vs %.8f" % (np.abs(r[I]).max(), Jr, np.median(J[I])))
    assert np.abs(r[I]).max() < 1e-6 and abs(Jr - np.median(J[I])) < 1e-8
