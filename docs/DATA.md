# Data

## Archives in `results/raw`

| archive | runs | content |
|---|---|---|
| `main_campaign_part1of2.zip` | 1165 | e2, e5, e7 |
| `main_campaign_part2of2.zip` | 1315 | e1, e1a, e1b, e2b, e3, e3b, e4, e5m, e6, e8, e9, e10 |
| `curved_smooth_and_e8_repeat.zip` | 70 | e10b, e8_repeat |
| `first_campaign.zip` | 679 | discarded first campaign, see below |

`SHA256SUMS` lists the checksums. `python scripts/unpack_results.py` checks them and writes `results/<suite>/`.

Each run is a pair of files named by the hash of its configuration:

- `<key>.json`: `suite`, `cfg` (configuration, see `src/suites.py`), `res` (errors, bounds, loss, times), `wall` (seconds),
  `started` (Unix time), `host_py` and `torch` (versions).
- `<key>.npz`: training history and, depending on the suite, profiles, test tables or network weights.

Frequent entries of `res`: `err_*` relative L2 error against the spectral reference, `abs_*` or `err_abs` absolute error,
`bound_*` computed error bound, `bound_rel` bound of the relative error (the certificate of the paper), `loss` training loss,
`time` seconds on one CPU thread. The module named by `cfg["kind"]` computes them. The same data, one row per run, are in `output/csv`.

## Other results

| path | content |
|---|---|
| `results/design` | network, chart and inverse problem of the slit example (`src/design.py`) |
| `results/cost` | timing of a classical finite-volume solver (`src/cost.py`) |
| `results/verification` | finite-volume solutions against the spectral references (`checks/finite_volume`) |
| `results/earlier/baseline_runs.csv` | 136 runs of an earlier three-field code; used only to test the error bound and the loss law |
| `results/earlier/design_first_run` | an earlier training of the design network, kept as a record; `d.log` is its original output, whose bounds are larger because `design.json` and `chart.csv` were evaluated again later with a sharper bound |
| `output` | tables, figures, numbers and csv files written by `analysis/analyse.py` |

## Runs kept as a record only

**First campaign** (`first_campaign.zip`, code in `archive/first_campaign/src`). It was stopped after 679 of 1745 runs. PyTorch's L-BFGS
drops curvature pairs with y·s ≤ 1e-10, so every method, the baselines included, stalled once the loss was small. The present code multiplies
the loss by a constant (see `src/train.py`), and all runs were repeated. The errors of this campaign do not measure the methods and
its run times are not reliable. Suite e1a measures the effect of the thresholds.

**Arm `layer` of e10** (60 runs). For the ellipse this trial function is not in H²: its residual is singular at the foci, so the computed
"bounds" of its ellipse runs are not error bounds. Suite e10b with a trial function that is smooth in x and y replaces it
(see the docstring of `src/curved.py`). The arm `soft` of e10 is used in the paper.

**e8_repeat** (10 runs). Suite e8 once more, with the constant m taken over the range of the absolute potential. Errors and certificates are
identical to e8. The paper uses the table and the timings of e8.
