# Verification and proof map

Lean 4.19.0 · mathlib v4.19.0 · 9 December 2026

| Group | Modules | Theorem declarations |
| --- | ---: | ---: |
| Integrated revision | 267 | 2,322 |
| Project dependencies | 258 | 3,613 |
| **Total** | **525** | **5,935** |

The two groups partition the packaged theorem modules. Their counts exclude the audit drivers and external libraries. All project modules were compiled from source with the pinned toolchain and the mathlib cache. After the parallel builds, the final pass recompiled changed sources and dependents in import order. The combined audit and individual checks ran against the resulting objects. No project object files are needed from a previous release.

The [audit driver](../lean/Audit.lean) traverses every project theorem’s dependencies, rejects axioms outside propext, Classical.choice and Quot.sound, and prints the statements of the main declarations. Both groups passed. The [separate driver](Entrypoints.lean) prints the axioms of 80 named results. Each reported exactly the same three standard axioms. The individual commands were checked in parallel batches and the output joined in source order. The supplied verifier runs the same commands in one file.

- [Full audit output](audit.txt) and [individual output](entrypoints.txt)
- [All 525 modules](modules.txt) and [changes from each earlier project](revision.txt)
- [Earlier finite formula](unification.txt), [moving tails](additions.txt) and [earlier Paper II](earlier-paper-II.txt)

## Checking the direction of the proof

The audit also traverses proof terms for four selected results. It requires the early-tail identity and the coefficient lower bound in `pointwise_tail`. It checks that `finite_remainder` uses the pointwise result. Neither may depend on `A002956.Joint.E`, `A002956.Joint.raw_estimate`, `A002956.Joint.budget_minimax` or `Joint.minimax`. Both `uniform_intervals` and `uniform_recovery` must use the pointwise estimate, the change of scale and its constant calculation. The latter must also use the interval midpoint lemma. These checks concern dependencies of declarations. Some modules import material used elsewhere in the two papers.

## Finding the claims

Use [BothPapers.lean](../lean/BothPapers.lean) to start with the joint result. The application namespace is A002956.Joint. The general interval lemmas are under the separate root namespace Joint. Paper I writes $m$ for the number of retained powers. Paper II and the joint code use $s$ for that order and $m=s+1$ for the new divisor index. The code’s E takes the order and the cutoff. At budget $b$ the order is degree b.

| Claim | Lean sources and names |
| --- | --- |
| Paper I, corrected expansion, sharp type and exponential criterion | [Unconditional](../lean/Unconditional.lean) and [ArithmeticResult](../lean/ArithmeticResult.lean) · ArithmeticLaw.corrected_expansion, sharp_uniform_type, fixed_correction, exponential_criterion |
| Paper I, Theorem 1.4 and the lower limit | [Assemble](../lean/Assemble.lean), [GevreyLower](../lean/GevreyLower.lean), [LinearType](../lean/LinearType.lean) · Power.Gevrey.exact_order, GevreyLower.coefficient_witness, coefficient_root_liminf |
| Paper I, (6.9) and (6.10) | [RawFloor](../lean/RawFloor.lean) and [PointwiseTail](../lean/PointwiseTail.lean) · raw_bounds, raw_limit, raw_unchanged, pointwise_tail, bessel_pointwise_tail |
| Paper I, finite maximum, p. 17 | [RawList](../lean/RawList.lean) · Joint.zero_list, raw_list, raw_error_of, finite_remainder |
| Paper II, design, intrinsic error and highest degree | [DivisorMinimax](../lean/DivisorMinimax.lean), [DesignStrict](../lean/DesignStrict.lean), [TailDesign](../lean/TailDesign.lean), [Rigidity](../lean/Rigidity.lean) · refines_canonical_iff, exact_design, budget_minimax, feasible_degree_iff |
| Paper II, loss and optimum, p. 3 | [StateInterval](../lean/StateInterval.lean), [LossIsometry](../lean/LossIsometry.lean) and [BothPapers](../lean/BothPapers.lean) · state_loss_iff, decoderLoss_eq_states, radius_eq_states, two_errors |
| Interval lemma, p. 4 | [LossIsometry](../lean/LossIsometry.lean), [ListEndpoints](../lean/ListEndpoints.lean), [IntervalLaw](../lean/IntervalLaw.lean) · probe_losses, loss_iff_endpoints, hausdorff_Icc, state_distance, interval_isometry |
| Theorem 4, finite lists (10)–(12) and all decoders | [Unread](../lean/Unread.lean), [StableModel](../lean/StableModel.lean), [BothPapers](../lean/BothPapers.lean) · unread_iff, stable_all, model_endpoints, interval_scheme, uniform_intervals, Accuracy.relative |
| Theorem 4, (14) and the midpoint | [FiniteOptimum](../lean/FiniteOptimum.lean), [IntervalLaw](../lean/IntervalLaw.lean), [UnifiedResult](../lean/UnifiedResult.lean) · formula_eq, formula_empty, midpoint_of_intervals, midrange_transfer, midrange_optimal, uniform_recovery |
| Theorem 4, proof on p. 8 | [RelativeTransfer](../lean/RelativeTransfer.lean) and [StableModel](../lean/StableModel.lean) · rate_absorb, raw_transfer, stable_profile |
| Theorems 5 and 6, two transitions | [Transition](../lean/Transition.lean), [JointResult](../lean/JointResult.lean), [UniformTail](../lean/UniformTail.lean), [UniversalRoot](../lean/UniversalRoot.lean), [UniversalLog](../lean/UniversalLog.lean) · joint_uniform, raw_before, relative_uniform, Tilt.Law.uniform_moving, Tilt.Law.uniform_late, Tilt.Law.uniform_root, Tilt.Law.uniform_transfer |
| Geometry of states, pp. 5 and 7 | [WorstState](../lean/WorstState.lean), [ConditionalShape](../lean/ConditionalShape.lean) · exists_worst_state, Shape.hausdorff, conditional_shape, conditional_relative, worst_shape, conditional_far |
| Equation (23) and Theorem 7 | [CompactModel](../lean/CompactModel.lean), [PaperII](../lean/PaperII.lean) · short_formula, obstruction_for_reference |
| Linear recovery and diagonal type | [SharpFloor](../lean/SharpFloor.lean), [LinearType](../lean/LinearType.lean) · diagonal_root, sharp_budget_root, linearFloor_minimum, linear_root, linearFloor_le_coefficientNorm |

The audit certifies the Lean declarations. The explanatory discussion, attribution, implementation guidance and historical review require ordinary editorial review. In particular, the audit gives no claim of priority. The refined secondary expansion for the logarithm of the uniform remainder in Paper I is distinguished from the sharp leading limit verified in Lean.

## Reproduction

Follow the [package instructions](../../divisor-recovery/README.md). The supplied verifier checks that the import closure equals the complete source inventory, compiles all sources into a new temporary directory and runs both drivers. First use requires fetching the external toolchain and dependencies. The inventory of checksums covers every package file except the checksum list itself.
