# Lean formalisation of the proofs

Lean 4.37.1 with Mathlib v4.37.1. In this folder:

    lake exe cache get
    lake build
    lake env lean Check.lean      # prints the axioms used by the 37 main theorems; stored output: axioms.log

There is no `sorry`, `admit` or additional axiom. All main theorems use only `propext`, `Classical.choice` and `Quot.sound`.

| part of the paper | theorems | file |
|---|---|---|
| maximum principle; one-field bounds | `lemma_mp`; `Setup.thm1_i`, `thm1_ii`, `thm1_iii` | OneField |
| residual and error in both directions; no lower bound in the L² norm alone | `Setup.residual_form`, `Setup.efficiency`, `no_L2_efficiency` | Efficiency |
| reaction terms of the 2:1 and steric models | `h21_lower`, `hst_pos` | Models |
| three-field bound | `three_field` | ThreeField |
| size of the layer in the loss; loss law | `signal_i`, `signal_sharp`, `signal_ii`, `signal_law` | Signal |
| ion-selective wall: bound and uniqueness | `membrane_bound`, `membrane_unique` | Membrane |
| single mode on the half line | `mode` | Mode |
| mean velocity in a slit | `Setup.mean_velocity` | MeanVelocity |
| channel flow: potential, velocity | `b2dphi_1`, `b2dphi_2`, `b2du` | ChannelPotential, ChannelFlow |
| inf-sup constant and its sharpness | `infsup`, `beta_sharp` | InfSup, BetaSharp |
| Poincaré and Hardy inequalities | `poincare`, `hardy` | WallIneq |
| mean velocity over a heterogeneous wall | `rate`, `rate_err` | Channel |
| curved walls (conditional) | `CurvedSetup.curved_l2`, `curved_sup`, `curved_grad`, `curvedU` | Curved, CurvedU |

## Limits

- The one-dimensional theorems use trial functions in H²(0,1), as in the paper.
- The channel theorems are proved for classically smooth fields (potential C³, velocity C², pressure C¹).
- The curved-wall theorems are conditional: Green's first formula and some properties of the outer normal are hypotheses.
- Existence of the exact solutions is not formalised; each theorem is about a given solution.
- Lean checks the mathematics, not the training programs or the quadrature error of the computed norms.
