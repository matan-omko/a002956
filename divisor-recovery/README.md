# Optimal recovery from divisor weights

Matan Sokolovsky · Paper II · 8 December 2026

Read **paper/Divisor-recovery.pdf** for the five-page argument. The [counting paper](../paper/A002956-preprint.pdf) supplies the asymptotic expansion used in §5. **Novelty-review.md** explains the literature, competing derivations, and uncertainty about priority.

## What the paper proves

We have a family of real weights \(w_d(n)\), multiplicative in the index across coprime factors. The weight at \(p^e\) takes three values according as the valuation of the input is below, equal to, or above \(e\). These values are zero, a positive peak and a strictly smaller positive tail.

1. **Optimal observations.** A prime-power reading settles two consecutive divisibility tests. The minimum cost to recover the first \(N\) weights is the number of primes and positive even prime powers up to \(N\). The unique nested optimum queries \(p\) at \(p\) and \(p^{2k+1}\) at \(p^{2k}\). At each cost increase every minimum design leaves exactly the same set of possible next profiles, even conditional on its full readings.
2. **Minimax errors.** The sharp error for a separated asymptotic expansion is half the largest oscillation of the next coefficient over the preceding profile. The lower block only has to carry the same information as the preceding profile. The last coefficient can be any function of the next profile. For separate prime-power targets a finite packing formula solves both the common-error and individual-tolerance problems.
3. **One fiber.** For decreasing profiles supported on multiples of an index, the worst oscillation is on the peak fiber for every gcd-compatible observation if and only if the loss from the peak is subadditive. The search reduces to a finite divisor set.
4. **Linear recovery.** A diagonal multiplier fixing constants is contractive exactly when the kernel \(K(i,j)=u_{\operatorname{lcm}(i,j)}\) is positive semidefinite. Equivalently, on each divisor set it is a unique convex combination of divisor projections. The deletion theorem follows by taking zero-one multipliers. For a missing weight \(w_m\), the uniform error floor \(2^{-\omega(m)}w_m(m)\) is attained precisely when every proper unitary divisor is available.
5. **Counting application.** For A002956 the six readings at \(2,3,5,7,8,27\) recover degrees zero through nine. At degree ten the sharp relative error constant is \(b_{11,0}/20\) on the \(n^{-5/2}\) scale. This follows from the original positive diagonal. It requires no conjecture about the other coefficients.

All observation sets here are fixed before seeing the input. Each exact weight costs one query, regardless of the index size. The asymptotic model allows the prescribed scale functions outside the coefficient decoders. It gives no runtime guarantee, finite-input estimate or result about adaptive sampling. The sparse-target theorem concerns prime-power targets. The single-row theorem also handles composite indices under the stated observation hypothesis.

The two fixed even-step formulas have first omitted profiles with the same level sets as the corresponding periodic coefficient. Exact recovery transfers to both profiles, while numerical minimax errors depend on the values being recovered. Section 5 also tests every linear design omitting the newest index on the divisors of that index, even when larger indices are observed.

## Verification

This project uses the link `lean/A002956` to [the core counting proofs](../lean/A002956). Keep that link when checking out or unpacking the repository. The [joint verification guide](../FORMALIZATION.md) covers the shared deductions in §5 under a separate build at `../extensions/lean/`.

Install elan, Git and Python 3.9 or newer. Initial fetching of Lean 4.19.0 and the mathlib v4.19.0 cache requires network access.

From `divisor-recovery/` run

~~~sh
cd lean
lake exe cache get
lake env python3 verify.py -j 4
~~~

The verification script builds every local module into a fresh temporary directory. It then runs **Audit.lean** and prints the main theorem statements. Reduce the job count if necessary. For the general theory alone, after the cache step, run the following.

~~~sh
lake env python3 verify.py --general -j 4
~~~

The shorter run compiles 34 modules independently of Paper I. The full run compiles 257 modules plus the audit entry point. For a persistent development build, the package also defines the Lake target **DivisorMinimax**.

The clean full replay audited 549 theorem declarations in 38 Paper II modules and 3,020 in 219 Paper I modules. These figures include private lemmas and compiler-generated declarations and can vary with elaboration settings. The only axiom dependencies in both groups were propext, Classical.choice and Quot.sound. The audit rejects unexpected axioms. Both clean runs used local copies of the pinned dependencies. The online bootstrap on an empty machine was not tested. See **verification/audit.txt** and **verification/BUILD.md**.

## Theorem map

Names below omit the enclosing namespace where it is clear from the file. The audit prints fully qualified signatures.

| Paper | Lean entry points in lean/ |
|---|---|
| §1, costs and nesting | Budget.lean · cost_le, design_covers, card_design. Schedule.lean · cost_card, threshold_at. Nested.lean · nested_unique |
| Theorem 1, conditional range | Information.lean · Dictionary.lift, Dictionary.fiber_image |
| §2, tolerances and maximum packing | Sparse.lean · minmax, run_card, queries_prefix. SparseAccuracy.lean · accurate_iff, accuracy_minmax. Bottleneck.lean · budget_radius |
| Theorem 2 | Triangular.lean · SameInfo, Triangular.sameInfo. Information.lean · SameInfo.attainable, minimax, next_pos |
| Fixed-design constant and transfer | ArithmeticInfo.lean · info_bound, info_witness. Triangular.lean · minimax, budget_iff. AsymptoticMinimax.lean · approximation_iff. WindowRecovery.lean · pair_recovery |
| Theorem 3 | Hull.lean · compatible_iff. RowDiameter.lean · Profile.subLoss_iff. SingleRow.lean · Profile.minimax_all_iff, dictionary_minimax, single_row_minimax |
| Euler information | WeightHull.lean · weight_projection_iff, recover_weight_iff |
| Theorem 4 | Projection.lean · project_gcd, project_nonneg. Multipliers.lean · survival_unique, contractive_multiplier_iff. Positivity.lean · contractive_iff_lcmPSD. Mask.lean · contractive_deletion_iff |
| Theorem 5 | LinearMinimax.lean · linear_sharp_iff. LinearBest.lean · linear_minimum, linear_strict. LinearTransfer.lean · linear_transfer_iff |
| §5, including both consecutive cases | Application.lean · relative_actual, scheduled, linear, prefix_result, classification. Closed.lean · sharp_closed. Six.lean · six, six_attained |

For the revised §5 application, [EvenAll.lean](../extensions/lean/EvenAll.lean) gives `EvenStep.all_three`, and [GevreyLower.lean](../extensions/lean/GevreyLower.lean) gives `GevreyLower.linear_witness`. These two entries are audited in the joint project.

The Lean rows use a periodic continuation to input zero. The analytic limit is over positive integers tending to infinity. The Lean formulation of a limsup bound uses eventual bounds for every strictly larger constant, so a competitor with unbounded scaled errors is handled explicitly.

To rebuild the PDF run Tectonic on **paper/Divisor-recovery.tex**. To check the archive's integrity run the following from `divisor-recovery/`.

~~~sh
sha256sum -c verification/SHA256SUMS
~~~
