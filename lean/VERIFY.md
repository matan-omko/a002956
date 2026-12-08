# Core proofs for A002956

The single entry point is `A002956.Core` under Lean 4.19.0 and Mathlib v4.19.0. Run these commands from the lean directory with elan installed.

```sh
python3 core_sources.py --strict
lake exe cache get
LEAN_NUM_THREADS=1 lake build A002956.Core
lake env lean -j1 -DElab.async=false AuditCore.lean
```

The Python command checks the import graph and required files. The Lean commands compile the proof and check dependencies on axioms. The audit rejects any axiom other than propositional extensionality, classical choice and quotient soundness. The ordinary commands `lake build A002956` and `lake env lean Audit.lean` cover the same proof via the umbrella module.

## Reading the statements

All names below start with `A002956.`. The order parameter in the lower-level estimates is `L = K + 1`. The functions `actual` and `relError` use the atom count including the singleton zero. The variable `x` denotes the inverse fourth root of the group order.

| Step | Declaration | Module |
|---|---|---|
| Leading equivalents | `leading_equivalents` | Unconditional |
| Pommerening's growth bounds and powers-of-two limit | `Pommerening.ell_isBigO`, `Pommerening.ell_isBigO_exp`, `Pommerening.ell_two_pow_ratio` | Pommerening |
| First correction and sharp remainder | `SecondOrder.first_estimate`, `SecondOrder.first_sharp` | SecondOrder |
| Replace atoms by quotient records | `Deep.localization` | DeepLocalization |
| Lift congruence and the finite stencil | `DeepBalance.local_estimate`, `DeepProfile.exact_stencil` | DeepBalance, DeepProfileOrder |
| Fixed-color partition asymptotics and the cost of differences | `AllColors.explicit_estimate`, `Deep.local_diff` | AllColorsExplicit, DeepDifference |
| Replace a fixed defect by differences | `Deep.profile` | DeepExpansion |
| Vanishing below the defect cutoff | `Deep.colour_vanish` | CoeffNext |
| Constant term, linear term and integrality | `Deep.constant_coeff`, `Deep.linear_coeff`, `Deep.denominator` | DeepFirst |
| Finite computation of the coefficients | `Deep.coeff_short`, `Deep.defect_coeff` | CoeffNext, DefectSeries |
| Partition and elementary approximations | `Deep.expansion`, `Deep.all_orders` | DeepExpansion, DeepTheorem |
| Sharpness over all inputs and the signed leading remainder | `Power.optimal`, `Power.signed_relative` | PowerOptimal, SignedRelative |
| Existence of local rows and uniqueness of the periodic expansion | `Power.exists_local`, `Power.canonical` | PowerCoefficients, PowerMain |
| Independence of row amplitudes over the real algebraic numbers | `Power.Local.individual_independent` | IndividualSeparation |
| Vanishing pattern and the signed and two-sided errors for the canonical polynomial | `Power.Local.omitted_C_zero_iff`, `Power.Local.canonical_signed`, `Power.Local.canonical_parity` | CanonicalParity |
| Order eight and the nine-row table | `Deep.coeff_nine`, `Deep.recover_E`, `Deep.recover_F` | DeepRecovery |
| Relative errors at order eight and eventual error below the inverse square | `relative_errors`, `strict_bounds_unconditional` | Unconditional |
| Two extra coefficients used for the sharp lower bounds | `Deep.sharp_coeff_2`, `Deep.parity_coeff_1_5` | SharpCoeff, ParityCoeff |
| Two-sided parity law for both approximations at order eight | `Power.exactParity_eight` | ParityEight |

The canonical parity theorem takes a family satisfying `Power.Local`. Its existence is proved by `Power.exists_local`. The optimality theorem for the partition and elementary approximations excludes a smaller little-o remainder along the whole sequence. An order-by-order two-sided parity assertion for both of them would be stronger.

The project retains the entire import closure of the four modules in `A002956/Core.lean`. Some supporting files prove more than the paper uses. Removing individual declarations within these files would require separate proof refactoring. `A002956/Lindemann/LICENSE` applies to the adapted proof of transcendence of π. The parent repository provides the project license.

## Reproduction notes

The first build fetches the pinned toolchain, dependencies and Mathlib cache. Several finite proofs use kernel reduction and can take minutes without console output. Keep the version pins and allow those jobs to finish. The [audit transcript](audit.txt) gives the declaration and module counts for this revision. The permitted axioms are `propext`, `Classical.choice` and `Quot.sound`.

From the repository root, `python3 lean/verify_rows.py` compares the article's table with an independent calculation and also checks the two extra coefficients. `python3 lean/verify_rows.py --order 8` prints just the nine rows.
