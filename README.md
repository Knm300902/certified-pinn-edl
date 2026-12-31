# certified-pinn-edl

Code, results and formal proofs for the paper

> M.-K. Nguyen, V.-S. Pham, *Layer-uniform a posteriori error bounds with explicit constants for electrokinetic problems with thin
> double layers* (manuscript).
> School of Mechanical Engineering, Hanoi University of Science and Technology, Hanoi, Vietnam.

The networks solve the Poisson–Boltzmann equation, the steady Poisson–Nernst–Planck equations at an ion-selective wall and
electroosmotic Stokes flow with electric double layers down to 10⁻⁴ of the channel width. Each trained network comes with an upper bound
of its own error, computed from the residual alone and without a reference solution.

**All rights reserved.** You may run the code to check the results of the paper. Any other use needs written permission, see [LICENSE](LICENSE).

## Installation

Python 3.11 or later:

    python -m venv .venv
    source .venv/bin/activate          # Windows: .venv\Scripts\activate
    pip install -r requirements.txt

A GPU is not needed: all runs use double precision on the CPU with one thread per run.

## Tables and figures from the stored runs (about a minute)

    python scripts/unpack_results.py
    python analysis/analyse.py
    python analysis/sharpness.py output/csv output/tables
    python analysis/choice.py output/csv output/tables

This rewrites `output/`: LaTeX tables, figures, `numbers.tex` (numbers quoted in the text), `checks.txt` (run counts, violated bounds,
largest error/bound ratios) and one csv file per suite. `sharpness.py` compares every bound with the true error (`tables/sharp.tex`) and counts the distinct comparisons;
runs that contain the same trained potential are counted once. `choice.py` sorts the runs for a plane charged wall by layer thickness and
wall charge and counts the runs with an error below 1 % (`tables/choice.tex`). The version stored here is the one of the paper.

## Tests and checks

    python -m pytest tests                                   # about one to two minutes
    python src/campaign.py --quick --limit 1 --out smoke     # one shortened run of every suite

`tests/test_suites.py` compares the definitions of all 2550 runs with the stored results. Longer checks are separate scripts:

| script | what it checks |
|---|---|
| `checks/check_flow_bound.py 0 20` | velocity bound for 20 random states (seed 0) |
| `checks/check_flow_rate.py` | bound of the mean velocity over a heterogeneous wall |
| `checks/check_curved_bounds.py` | three bounds on curved walls, 144 random states |
| `checks/check_quadrature.py` | the certificates do not depend on the quadrature |
| `checks/finite_volume/compare_flow.py 0.05` | flow reference against an independent finite-volume code |
| `checks/finite_volume/compare_membrane.py` | the same for the ion-selective wall |

## Repeating the training runs

    python src/campaign.py --status
    python src/campaign.py --suite e2 --workers 8 --out rerun
    python src/campaign.py --workers 20 --out rerun          # all 2550 runs
    python src/design.py --train                             # slit example; overwrites results/design
    python src/cost.py                                       # classical solver; overwrites results/cost

`--out rerun` keeps the stored runs untouched; without it, runs that are already in `results/` are skipped. An interrupted campaign continues
with the same command. The full set takes on the order of a day on a 24-core desktop processor. Trained networks can differ in the last digits, and in single hard
cases by more, between processors and library versions.

| suite | runs | question | output |
|---|---|---|---|
| e1 | 270 | formulation × constraints × points: why does the three-field network fail? | `tables/e1` |
| e1a | 75 | effect of the absolute thresholds of the optimisers | `tables/e1a` |
| e1b | 150 | loss and error of the usual network over (λ, K) | `figures/loss_law` |
| e2 | 600 | one-field network, three trial spaces | `tables/e2`, `figures/charge` |
| e2b | 150 | two layer-adapted networks from the literature | `tables/e2b` |
| e3 | 105 | remedies that keep three fields | `tables/e3` |
| e3b | 110 | single changes to the three-field network | `tables/e3b` |
| e4 | 140 | number of points, width, depth | `tables/e4`, `figures/aliasing` |
| e5 | 90 | heterogeneous flow: trial spaces | `tables/e5` |
| e5m | 60 | heterogeneous flow: mass-consistent velocity split | `tables/e5m` |
| e6 | 120 | asymmetric and finite-size electrolytes | `tables/e6` |
| e7 | 475 | ion-selective wall below and above the limiting current | `tables/e7phi`, `tables/e7J`, `figures/membrane` |
| e8 | 10 | one network for a family of slits | `tables/e8` |
| e8_repeat | 10 | e8 once more (record) | |
| e9 | 5 | one network for a family of heterogeneous walls | `tables/e9` |
| e10 | 120 | curved walls: soft constraints, and an older trial function (record) | `tables/e10` |
| e10b | 60 | curved walls: trial function of the paper | `tables/e10` |

## Contents

| folder | content |
|---|---|
| `src` | networks, trial functions, error bounds, optimisers, reference solvers; `suites.py` defines the runs, `campaign.py` runs them |
| `analysis` | scripts for all tables and figures |
| `output` | its output |
| `results` | archives of all runs and the smaller result files, described in [docs/DATA.md](docs/DATA.md) |
| `tests`, `checks` | tests and longer numerical checks |
| `lean` | Lean 4 formalisation of the proofs, see [lean/README.md](lean/README.md) for coverage and limits |
| `archive/first_campaign` | code of a discarded first campaign, kept because its results are part of the data set |

| module in `src` | problem |
|---|---|
| `reduced1d.py`, `param1d.py` | one-field network at a plane wall; one network for a family |
| `threefield.py`, `ablation.py` | usual three-field network and its variants |
| `literature.py` | two published layer-adapted networks |
| `membrane.py`, `hastings.py` | ion-selective wall |
| `flow2d.py`, `param2d.py` | electroosmotic flow over heterogeneous walls |
| `curved.py` | circular and elliptical channels |
| `reference.py`, `ref_curved.py` | spectral reference solutions |
| `nets.py`, `train.py` | networks with forward derivatives; Adam, SOAP, L-BFGS |

The code was reformatted and the run scripts were merged after the runs were made; the numerical routines are unchanged.

## Citation

See [CITATION.cff](CITATION.cff).
