"""Table 'choice': where each method is reliable on a plane charged wall, by layer thickness and wall charge.
Uses only the stored runs (one csv file per suite, written by analyse.py).
Entries: median relative error of the potential (runs with an error below 1 % / all runs).
Usage: python choice.py <folder with the csv files> <folder for choice.tex>"""

import math
import pathlib
import sys

import pandas as pd

C, OUT = pathlib.Path(sys.argv[1]), pathlib.Path(sys.argv[2])
LAM = [0.1, 0.01, 0.001, 0.0001]
TOL = 0.01


def rd(suite):
    return pd.read_csv(C / f"{suite}.csv")


def sci(v):
    """1.2e-5 as LaTeX; values from 0.1 to 100 in plain notation (same rule as analyse.py)."""
    if 0.0995 <= v < 100:
        return f"{v:.2g}" if v < 10 else f"{v:.0f}"
    e = math.floor(math.log10(v))
    m = v / 10**e
    if round(m, 1) >= 10:
        m, e = m / 10, e + 1
    return rf"{m:.1f}\cdot10^{{{e}}}"


e1, e1b, e2, e2b, e3b = (rd(s) for s in ("e1", "e1b", "e2", "e2b", "e3b"))
usual = pd.concat([d[(d.form == "pnp") & (d.bc == "soft")] for d in (e1, e1b)])
usual = usual.drop_duplicates(["lam", "K", "seed", "pts", "err_phi"])  # K=2 belongs to both suites
M = {
    "A": ("three fields, soft constraints", usual),
    "A$'$": ("A with boundary weight 100", e3b[e3b.wbc == 100]),
    "B": ("three fields, $J_i$, layer lift", e1[(e1.form == "flux") & (e1.bc == "layer")]),
    "C": ("one field, soft constraints", e1[(e1.form == "pb") & (e1.bc == "soft")]),
    "D": ("one field, unscaled layer functions", e2[(e2.ver == "v1") & (e2.adaptive == True)]),  # noqa: E712
    "E": (r"one field, three-scale \cite{hu2026unified}", e2b[e2b.method == "stretched"]),
    "F": ("one field, present trial space", e2[e2.ver == "v2"]),
}
BLOCK = [
    (r"low charge, $S\le1$", lambda d: d.S < 1.5, ["A", "B", "C", "D", "E", "F"]),
    (r"high charge, $2\le S\le10$", lambda d: d.S > 1.5, ["A", "A$'$", "D", "E", "F"]),
]
rows = []
for title, cond, keys in BLOCK:
    rows += [r"\midrule", rf"\multicolumn{{5}}{{l}}{{{title}}}"]
    good = {l: [] for l in LAM}
    for k in keys:
        name, d = M[k]
        d = d[cond(d)]
        c = []
        for l in LAM:
            x = d[d.lam == l].err_phi
            n = int((x < TOL).sum())
            if len(x) and n == len(x):
                good[l].append(k)
            c.append(f"${sci(x.median())}$ ({n}/{len(x)})" if len(x) else "--")
        rows.append(f"{k}: {name} & " + " & ".join(c))
        print(title, k, name, "S from", sorted(set(d.S.round(4)))[0], "to", sorted(set(d.S.round(4)))[-1], c)
    rows.append(r"every run below 1\% & " + " & ".join(", ".join(good[l]) for l in LAM))
t = "\\begin{tabular}{lcccc}\\toprule\nmethod & $\\lambda=10^{-1}$ & $10^{-2}$ & $10^{-3}$ & $10^{-4}$\\\\\n"
t += "\n".join(r if r == r"\midrule" else r + r"\\" for r in rows) + "\n\\bottomrule\n\\end{tabular}\n"
(OUT / "choice.tex").write_text(t, encoding="utf8")

print("\nusual three-field network, all layer thicknesses")
for name, d in (("S<=1", usual[usual.S < 1.5]), ("S>=2", usual[usual.S > 1.5])):
    for l, x in d.groupby("lam"):
        print(f"{name} lambda={l:g}: {int((x.err_phi < TOL).sum())} of {len(x)} below 1 %, largest {x.err_phi.max():.2g}")
for p, x in M["B"][1][M["B"][1].lam == 0.001].groupby("pts"):
    print("B, lambda=0.001,", p, "points:", int((x.err_phi < TOL).sum()), "of", len(x))
