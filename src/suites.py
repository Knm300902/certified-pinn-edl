"""Definitions of all training runs of the paper: suites() maps a suite name to its list of configurations.

A configuration is a plain dictionary.  'kind' names the module whose run(cfg) performs the training, the
other entries are documented in that module.  The hash of the dictionary (campaign.key) is the file name of
the result, so a changed entry gives a new run and never overwrites an old one.

e1   formulation x constraints x points              e1a  the same optimisers with their absolute thresholds
e1b  usual three-field PINN over (lambda, K)         e2   one-field PINN, three trial spaces
e2b  two layer-adapted networks from the literature  e3   remedies that keep three fields
e3b  single changes to the three-field PINN          e4   points, width, depth
e5   heterogeneous flow, trial spaces                e5m  heterogeneous flow, velocity splits
e6   asymmetric and finite-size electrolytes         e7   ion-selective wall
e8   one network for a family of slits               e8_repeat  e8 once more (see docs/DATA.md)
e9   one network for a family of walls               e10  curved walls, arms 'soft' and 'layer'
e10b curved walls, arm 'smooth' (the trial function of the paper)
"""

import itertools

SEEDS = range(5)


def product(**kw):
    """All combinations of the given lists, as dictionaries."""
    return [dict(zip(kw, values)) for values in itertools.product(*kw.values())]


def e1():
    return [
        dict(kind="threefield", K=2.0, **c)
        for c in product(
            seed=SEEDS,
            lam=[0.1, 0.01, 0.001],
            form=["pnp", "flux", "pb"],
            bc=["soft", "poly", "layer"],
            pts=["uniform", "clustered"],
        )
    ]


def e1a():
    three = [
        dict(kind="threefield", K=2.0, bc="soft", pts="uniform", absolute=True, **c)
        for c in product(seed=SEEDS, lam=[0.1, 0.01, 0.001], form=["pnp", "flux", "pb"])
    ]
    one = [
        dict(kind="reduced1d", seed=c["seed"], lam=c["lam"], K=c["S"] / c["lam"], ver="v2", n=500, adaptive=True, absolute=True)
        for c in product(seed=SEEDS, lam=[0.001, 0.0001], S=[1.0, 5.0, 10.0])
    ]
    return three + one


def e1b():
    return [
        dict(kind="threefield", form="pnp", bc="soft", pts="uniform", **c)
        for c in product(seed=SEEDS, lam=[0.1, 0.05, 0.02, 0.01, 0.005], K=[1.0, 2.0, 5.0, 10.0, 20.0, 50.0])
    ]


def e2():
    runs = []
    for c in product(seed=range(10), lam=[0.1, 0.01, 0.001, 0.0001], S=[0.5, 1.0, 2.0, 5.0, 10.0]):
        b = dict(kind="reduced1d", seed=c["seed"], lam=c["lam"], K=c["S"] / c["lam"])
        runs += [
            dict(b, ver="v1", n=200, adam=3000, lbfgs=25, loss="mean"),  # unscaled trial space, short training
            dict(b, ver="v1", n=500, adaptive=True),  # unscaled trial space, equal budget
            dict(b, ver="v2", n=500, adaptive=True),  # present method
        ]
    return runs


def e2b():
    return [
        dict(kind="literature", method=c["method"], lam=c["lam"], K=c["S"] / c["lam"], seed=c["seed"])
        for c in product(seed=SEEDS, lam=[0.01, 0.001, 0.0001], S=[0.5, 1.0, 2.0, 5.0, 10.0], method=["stretched", "corrector"])
    ]


def e3():
    runs = []
    for c in product(seed=SEEDS, lam=[0.1, 0.01, 0.001]):
        b = dict(kind="threefield", K=2.0, bc="soft", **c)
        runs += [
            dict(b, form="pnp", pts="uniform", weights="ntk"),
            dict(b, form="pnp", pts="uniform", opt="soap", adam=40000),
            dict(b, form="pnp", pts="clustered", opt="soap", adam=40000, weights="ntk"),
            dict(b, form="pnp", pts="clustered", scaled=True),
            dict(b, form="flux", pts="clustered", scaled=True),
            dict(b, form="flux", pts="clustered", scaled=True, opt="soap", adam=40000),
            dict(b, form="pb", pts="clustered", scaled=True),
        ]
    return runs


def e3b():
    changes = (
        dict(single=True),
        dict(wbc=10.0),
        dict(wbc=100.0),
        dict(wbc=1000.0),
        dict(gradnorm=True),
        dict(n=2000),
        dict(width=64),
        dict(depth=10),
        dict(fourier=True),
        dict(positive=True),
    )
    b = dict(kind="ablation", pts="uniform")
    runs = [dict(b, K=2.0, lam=lam, seed=s, **c) for s in SEEDS for lam in (0.01, 0.001) for c in changes]
    runs += [dict(b, K=20.0, lam=0.1, seed=s, **c) for s in SEEDS for c in (dict(positive=True), dict(wbc=100.0))]
    return runs


def e4():
    b = dict(kind="reduced1d", ver="v2", lbfgs=5000, lam=0.001)
    runs = [
        dict(b, K=c["S"] / 0.001, seed=c["seed"], n=c["n"]) for c in product(S=[1.0, 5.0], n=[100, 200, 500, 1000, 2000, 4000], seed=SEEDS)
    ]
    runs += [
        dict(b, K=c["S"] / 0.001, seed=c["seed"], n=2000, width=c["width"], depth=c["depth"])
        for c in product(S=[1.0, 5.0], width=[20, 40, 80], depth=[2, 3, 4], seed=SEEDS)
        if (c["width"], c["depth"]) != (40, 3)
    ]
    return runs


def e5():
    return [
        dict(kind="flow2d", **c)
        for c in product(seed=SEEDS, lam=[0.05, 0.01, 0.001], pot=["layer", "poly"], vel=["split", "direct", "dirlay"])
    ]


def e5m():
    return [dict(kind="param2d", **c) for c in product(seed=SEEDS, lam=[0.05, 0.01, 0.001], vel=["matched", "split"], hardy=[True, False])]


def e6():
    models = (("2to1", 1, 0.0), ("2to1", -1, 0.0), ("steric", 1, 0.05), ("steric", 1, 0.2))  # reaction, sign of K, nu
    return [
        dict(kind="reduced1d", ver="v2", adaptive=True, n=500, seed=c["seed"], lam=c["lam"], K=sign * c["S"] / c["lam"], reaction=r, nu=nu)
        for c in product(seed=SEEDS, lam=[0.01, 0.001], S=[1.0, 3.0, 10.0])
        for r, sign, nu in models
    ]


def e7():
    methods = (
        (dict(method="reduced", base="composite"), (2.0, 5.0, 10.0, 20.0, 25.0)),
        (dict(method="reduced", base="matched"), (2.0, 5.0, 10.0)),
        (dict(method="reduced", base="linear"), (2.0, 5.0, 10.0, 20.0)),
        (dict(method="slotboom", base="linear"), (2.0, 5.0, 10.0, 20.0)),
        (dict(method="three", base="linear", adam=20000), (2.0, 10.0, 20.0)),
    )
    return [
        dict(kind="membrane", seed=s, lam=lam, K=K, **m)
        for s in SEEDS
        for lam in (0.1, 0.02, 0.01, 0.002, 0.001)
        for m, Ks in methods
        for K in Ks
    ]


def e8():
    return [dict(kind="param1d", seed=s, width=w) for s in SEEDS for w in (32, 64)]


def e9():
    return [dict(kind="param2d", family=True, seed=s, np_lb=256, budget=(30000, 3000, 40000, 4000)) for s in SEEDS]


def _curved(arms):
    return [
        dict(kind="curved", shape=shape, b=b, lam=lam, S0=S0, alpha=0.5, arm=arm, seed=s)
        for s in SEEDS
        for shape, b in (("circle", 1.0), ("ellipse", 0.5))
        for lam in (0.05, 0.01, 0.001)
        for S0 in (2.0, 5.0)
        for arm in arms
    ]


def e10():
    return _curved(("layer", "soft"))


def e10b():
    return _curved(("smooth",))


def suites():
    return dict(
        e1=e1(), e1a=e1a(), e1b=e1b(), e2=e2(), e2b=e2b(), e3=e3(), e3b=e3b(), e4=e4(), e5=e5(), e5m=e5m(),
        e6=e6(), e7=e7(), e8=e8(), e8_repeat=e8(), e9=e9(), e10=e10(), e10b=e10b(),
    )  # fmt: skip


def quick(cfg):
    """The same run with a few training steps, to check that the code works."""
    kind = cfg["kind"]
    if kind == "flow2d":
        return dict(cfg, budget=(20, 10, 20, 10), ny=40, nx=8)
    if kind == "param2d":
        return dict(cfg, budget=(20, 10, 20, 10), np_lb=6, ntest=3)
    if kind == "curved":
        return dict(cfg, adam=20, lbfgs=10, n=16)
    cfg = dict(cfg, adam=60, lbfgs=20)
    if kind == "param1d":
        cfg["ntest"] = 5
    if cfg.get("adaptive"):
        cfg["max_rounds"] = 2
    return cfg
