# From the paper to Lean

For Paper I, Theorem 1.1, start with [fixed_correction](extensions/lean/ArithmeticResult.lean) and [D_lower](extensions/lean/DivisorCost.lean). The first gives a single correction bounded by $e^{-\eta D(n)}$ and the second gives $D(n)\gg n^{1/4}$. The coefficient identification and Corollary 1.2 use the fixed-order results below.

For the underlying counting argument, start with [Core.lean](lean/A002956/Core.lean). The [declaration map and build commands](lean/VERIFY.md) give the exact names. The [audit driver](lean/AuditCore.lean) checks the union of axiom dependencies over all imported project theorems, then prints the counting definitions and central statements.

## Fixed-order counting proof

All names have prefix `A002956.`. The group order is `n`, and the lower-level cutoff `L` equals the paper's $K+1$.

| Preprint | Lean |
|---|---|
| §1, leading term and first correction | `leading_equivalents`, `SecondOrder.first_estimate`, `SecondOrder.first_sharp` |
| Section 1, Pommerening's questions | `Pommerening.ell_isBigO`, `Pommerening.ell_isBigO_exp`, `Pommerening.ell_two_pow_ratio` |
| §1, two divisor sums | `Deep.all_orders`, `Power.optimal` |
| §1, uniquely determined periodic polynomial | `Power.canonical`, `Power.exists_local`, `Power.Local.canonical_parity` |
| Sections 2 and 3, counting and differences | `Deep.localization`, `Deep.profile`, `Deep.colour_vanish`, `Deep.expansion` |
| Section 4, partition estimate and cancellation | `AllColors.explicit_estimate`, `Deep.local_diff`, `Power.Local.individual_independent` |
| Table 1 and the nine-row corollary | `Deep.coeff_nine`, `Deep.recover_E`, `Deep.recover_F`, `Power.exactParity_eight`, `strict_bounds_unconditional` |

The hypothesis `Power.Local` in the parity theorem specifies a family of row coefficients. The family exists by `Power.exists_local`, and uniqueness identifies its expansion with the canonical one.

The two growth bounds answer Questions 2–4 after enlarging the constants on a finite initial interval. The powers-of-two limit disproves Question 1. The stronger statement for all sufficiently large even inputs follows in the text from the first correction and $\varphi(n)\le n/2$ on even inputs.

## Even spacings, growing orders and arithmetic accuracy

The [extension project](extensions/lean/) has a separate Lean search path. It includes its own dependencies. Keep the earlier `lean/` project intact and run each build from its own directory. Names in the table again start with `A002956.`.

| Claim | Extension source and declaration |
|---|---|
| §3, strip and quotient geometry | [WrappedBand](extensions/lean/WrappedBand.lean) · `PopularPairs.positive_band` and [WrappedGeometry](extensions/lean/WrappedGeometry.lean) · `PopularPairs.wrapped_geometry` |
| §4, factorial-scaled oddness and the converse | [EvenRows](extensions/lean/EvenRows.lean) · `EvenStep.actual_odd`, `EvenStep.odd_iff_even` |
| §4, change of variable and fixed-order expansion | [EvenTransfer](extensions/lean/EvenTransfer.lean) · `EvenStep.transfer` and [EvenRates](extensions/lean/EvenRates.lean) · `EvenStep.expansion` |
| §4, all three parity laws and equality of level sets | [EvenAll](extensions/lean/EvenAll.lean) · `EvenStep.all_three`, `EvenStep.rounded_sharp` |
| §5, rounded nodes | [EvenRounded](extensions/lean/EvenRounded.lean) · `EvenStep.rounded_least`, `EvenStep.node_mass` |
| Coefficient lower bound and Paper II §5 | [GevreyLower](extensions/lean/GevreyLower.lean) · `GevreyLower.linear_witness`, `GevreyLower.coefficient_witness`, `GevreyLower.coefficient_obstruction` |
| §§1 and 5, matching coefficient bounds for every positive degree | [Assemble](extensions/lean/Assemble.lean) · `Power.Gevrey.exact_order` |
| §5, stability under errors in the partition values | [AdaptiveNorm](extensions/lean/AdaptiveNorm.lean) · `EvenStep.rounded_savings`, `EvenStep.fixed_savings` |
| §5, elementary sums versus the polynomial | [Aggregate](extensions/lean/Aggregate.lean) · Power.Gevrey.elementary_aggregate and [MeshAggregate](extensions/lean/MeshAggregate.lean) · Power.Gevrey.adaptive_elementary and [WideAggregate](extensions/lean/WideAggregate.lean) · Power.Gevrey.bounded_elementary |
| §§5–6, finite contour expansion and arc lower bound | [PolarExpansion](extensions/lean/PolarExpansion.lean) · Circle.all_polar_arcs and [PolarLower](extensions/lean/PolarLower.lean) · CircleArc.normalized_lower |
| §5, uniform estimate for a partition integral | [UniformPolar](extensions/lean/UniformPolar.lean) · `Circle.uniform_polar` |
| §6, supremum given upper and lower estimates | [SharpSup](extensions/lean/SharpSup.lean) · `PolarEnvelope.uniform_type` and [SharpApplication](extensions/lean/SharpApplication.lean) · `PolarEnvelope.sharp_canonical` |
| §6, divisor criterion for the cost | [CostGap](extensions/lean/CostGap.lean) · `ArithmeticLaw.gap_cost_iff` |
| §6, factorization of inputs with a divisor gap | [FactorShape](extensions/lean/FactorShape.lean) · `ArithmeticLaw.gap_iff_factor` |
| §§3 and 6, exponential localization and comparison with the full model | [LocalizationRate](extensions/lean/LocalizationRate.lean) · `GeometricSieve.exponential_localization` and [FullExponential](extensions/lean/FullExponential.lean) · `Correction.full_exponential` |
| §6, principal model and secondary rows | [PrincipalExponential](extensions/lean/PrincipalExponential.lean) · `Correction.principal_exponential` and [ConcreteRows](extensions/lean/ConcreteRows.lean) · `Correction.secondary_estimates` |
| §6, common reference depth and sharp uniform limit | [Unconditional](extensions/lean/Unconditional.lean) · `ArithmeticLaw.analytic_inputs_uniform`, `ArithmeticLaw.sharp_uniform_type` |
| §6, fixed correction and arithmetic accuracy | [ArithmeticResult](extensions/lean/ArithmeticResult.lean) · `ArithmeticLaw.fixed_correction`, `ArithmeticLaw.signed_error`, `ArithmeticLaw.exponential_criterion` |
| §6, variable depth and bounded spacings | [Unconditional](extensions/lean/Unconditional.lean) · `ArithmeticLaw.arithmetic_error_law`, `ArithmeticLaw.elementary_error_law` |

From the repository root, with elan and Python 3.10 or later, run the core checks in [lean/VERIFY.md](lean/VERIFY.md). Then check the extension separately.

```sh
cd extensions/lean
lake exe cache get
lake env python3 verify.py -j 3
```

The fixed-order statement quantifies over the cutoff **before** the limit in $n$. In particular, `rounded_sharp` fixes the cutoff. To compare successive orders, keep the row spacings fixed. The growth estimates in §§5–6 require uniform control of the constants. The coefficient norm bounds $c_1^k\sqrt{k!}\le\|C_k\|_\infty\le C^k\sqrt{k!}$ are unconditional in Lean. The factorization criterion is also unconditional as a theorem of arithmetic. For integers $B\ge1$ and $n>B^6$, exclusion of divisors in $(B,\sqrt n/B)$ amounts exactly to $n=bp$ or $n=bpq$ with $b\le B$, primes $p\le q$ and $bq\le B^2p$ in the second case.

**From the count to the error law.** [Anchor](extensions/lean/Anchor.lean) collects three estimates in `ArithmeticLaw.AnalyticInputs`. The extension proves all three for a common reference depth $\lfloor\delta\sqrt n\rfloor$ for every sufficiently small fixed $\delta>0$. The correction uses this same depth at every order. The arithmetic law allows the requested depth to vary between positive multiples of $\sqrt n$ with a sufficiently small upper multiple. For the elementary sum this upper multiple may depend on the mesh bound $B$. The sharp uniform limit is for the polynomial error.

## Paper II

[Paper II](divisor-recovery/paper/Divisor-recovery.pdf) is proved in the same [extension project](extensions/lean/). Start with [BothPapers](extensions/lean/BothPapers.lean), which states the joint results: the zero and optimal predictions (`two_errors`), the finite interval endpoints (`model_endpoints`) and the estimate on every tail for all large orders (`uniform_intervals`). Paper I, Corollary 6.4 is `pointwise_tail` in [PointwiseTail](extensions/lean/PointwiseTail.lean). The application namespace is `A002956.Joint`; the general interval lemmas, such as `Joint.interval_isometry`, are in the root namespace `Joint`. The [proof map](extensions/verification/README.md) links every theorem to its declarations and gives the combined audit: 5,935 theorem declarations in 525 modules, 80 named results with axioms `propext`, `Classical.choice` and `Quot.sound`, and four dependency checks on the direction of the proof. The earlier 38-module standalone project in [divisor-recovery/lean](divisor-recovery/lean/) is kept for the five-page version.

## Where the arguments differ

The extension uses `PopularPairs.wrapped_geometry` for its quotient construction. The original counting project retains its own proof of localization to each fixed algebraic order. It uses the coarser condition `quarterCost g b < L` in `Deep.kept`. The profile estimate and `Deep.colour_vanish` discard the excess terms, yielding `Deep.coeff_short`. The extension proves the exponential exceptional-set bound of Paper I §3 separately in `GeometricSieve.exponential_localization`.

The paper invokes the exact series of Iskander, Jain and Talvola to obtain the fixed-color partition estimate. Lean proves the estimate independently by contour integration. The transcendence argument uses an [adaptation of Yuyang Zhao's work](lean/A002956/Lindemann.lean) under the [Apache 2.0 license](lean/A002956/Lindemann/LICENSE).

The [table checker](lean/verify_rows.py) separately compares the printed numbers with the finite counting rule. The decimal plots, exact-enumeration programs and typeset text have separate checks.
