#!/usr/bin/env python3
"""Second campaign, same driver and same result format as run.py.

    python run_extra.py --suite all --workers 20
e1b : seeds 3 and 4 of the (lambda, K) map (stored with the first three)
e2b : published layer-adapted networks on the reduced 1D problem
e5m : heterogeneous flow with the mass-consistent split (compare with e5)
e9  : one network for a four-parameter family of heterogeneous walls
"""
import run

_main, _quick = run.suites, run.quick


def suites():
    S = {}
    S["e1b"] = _main()["e1b"] + [dict(c, seed=s) for s in (3, 4) for c in _main()["e1b"] if c["seed"] == 0]
    S["e2b"] = [dict(kind="literature", method=m, lam=l, K=c / l, seed=s) for s in range(5) for l in (0.01, 0.001, 0.0001)
                for c in (0.5, 1.0, 2.0, 5.0, 10.0) for m in ("stretched", "corrector")]
    S["e5m"] = [dict(kind="param2d", vel=v, hardy=f, lam=l, seed=s) for s in range(5) for l in (0.05, 0.01, 0.001)
                for v, f in (("matched", True), ("matched", False), ("split", True), ("split", False))]
    S["e9"] = [dict(kind="param2d", family=True, seed=s, np_lb=256, budget=(30000, 3000, 40000, 4000)) for s in range(5)]
    return S


def quick(c):
    small = dict(budget=(20, 10, 20, 10), np_lb=6, ntest=3)
    return dict(c, **small) if c["kind"] == "param2d" else _quick(c)


run.suites, run.quick = suites, quick
work = run.work

if __name__ == "__main__":
    run.main()
