# Verifying the formalization

The project pins Lean 4.19.0 and Mathlib v4.19.0 in `lean-toolchain` and `lake-manifest.json`. The archive includes the project sources. The compiler, external packages and Mathlib cache are obtained separately. Use a system with Git and Lean’s elan toolchain manager. Start in this directory.

## Standard build

```sh
lake exe cache get
LEAN_NUM_THREADS=1 lake build A002956
lake env lean -j1 -DElab.async=false Audit.lean
```

For a sequential rebuild with an isolated output directory, fetch the Mathlib cache and run `lake env python3 verify_serial.py`. It follows all imports, checks that every project source is reachable, runs the audit and compares the finite coefficient tables. Large certificate modules can take several minutes. The audit may also take several minutes.

The build uses Lean 4.19.0 and Mathlib 4.19.0. The audit covers 8,637 theorem declarations in 387 modules and checks that every axiom dependency belongs to `[propext, Classical.choice, Quot.sound]`. The selection uses source modules so that it also covers private helpers and the global names in the bundled prime number theorem dependency. See [audit.txt](audit.txt) for the statements and the result. The main audit traverses all dependencies once. For the slower optional per-theorem breakdown run `lake env lean -j1 -DElab.async=false AuditIndividual.lean`. The individual checks for the new closing statements are recorded in [sign-axioms.txt](sign-axioms.txt).

## The arithmetic classification and limiting spectrum

To inspect just the classification and eventual count, build `A002956.SignClassification`. The spectrum and counting asymptotics in `A002956.SignTheorems` additionally import the prime number theorem. The [13 upstream modules](A002956/SignPrimes/PNT/README.md) are included under Apache 2.0. No separate checkout is needed.

```lean
import A002956.SignTheorems
open A002956.Sign
#check classification
#check eventual_count
#check count_asymptotic
#check excess_asymptotic
#check failure_density_one
#check limiting_spectrum
#print axioms A002956.Sign.classification
#print axioms A002956.Sign.limiting_spectrum
```

## Inspect the final statement

In a Lean file under this project, the following commands show the conclusion, the intermediate bounds and their dependencies.

~~~lean
import A002956
#check A002956.strict_bounds_reduced
#print axioms A002956.strict_bounds_reduced
#check A002956.Trim.relative
#check A002956.Trim.scaled
#check A002956.Trim.demo_range
#check A002956.Trim.ready_barrier
#check A002956.Low.stable_eleven
#check A002956.Low.obstruction
#print A002956.Trim.Huge
#print A002956.relError
~~~

The displayed ceiling uses the natural exponential and a real exponent. Its numerical evaluation is unnecessary. Lean proves that the ceiling condition implies the required logarithmic inequality.

## Reading order

The article develops the count from the partition construction. For the first correction inspect SecondOrder.first_estimate and SecondOrder.first_sharp. For the general expansion inspect Deep.all_orders and Power.optimal. For the worked nine-row result inspect Deep.coeff_nine, Deep.recover_E, Deep.recover_F, Trim.relative and strict_bounds_reduced.

The lettered theorems and section numbers in the detailed tables below refer to the [supplement](../paper/A002956-reference.pdf), which has its own numbering.

All declarations below are in the namespace `A002956`. The article uses n for group order and includes the singleton zero.

| Supplement | File under A002956/ | What to inspect |
|---|---|---|
| Definitions | Basic.lean, Asymptotic.lean | `IsAtom`, `a`, `partitions`, `formulaRow`, `E`, `F`, `relError` |
| Main theorem | DeepExpansion.lean, DeepTheorem.lean | `Deep.expansion` for L = K + 1 and `Deep.all_orders` for K ≥ 0 |
| Coefficients | DeepCoefficients.lean, DeepFirst.lean, DeepTen.lean | `Deep.coeff`, `Deep.stable`, `Deep.den_dvd`, `Deep.pointed_coeff`, `Deep.linear_coeff` |
| Original specialization | DeepRecovery.lean | `Deep.coeff_nine`, `Deep.recover_E`, `Deep.recover_F` |
| Theorems A and B | Unconditional.lean | `estimates`, `absolute_bounds`, `leading_equivalents`, `relative_errors`, `strict_bounds_unconditional` |
| Corollaries for ℓ(n) = a(n) − 1 | Pommerening.lean | `Pommerening.ell`, `ell_add_one`, `ell_isBigO`, `ell_isBigO_exp`, `ell_two_pow_ratio` |
| First correction | SecondOrder.lean, Refinement.lean | `SecondOrder.correction`, `partition_correction`, `quarter_sharp` |
| Distribution | BandsCluster.lean, BandsDistribution.lean | `SecondOrder.subsequential_limits`, `empirical_distribution` |
| Sharpness for the pair | SharpJoint.lean | `gapConstant`, `prime_separation_relative`, `joint_sharpness` |
| Local analytic expansion | PowerShape.lean, PowerUniqueness.lean, PowerLocal.lean | `Power.shape_eq`, `shape_analytic`, `Fit.extract`, `local_expansion` |
| Canonical periodic expansion | PowerPolynomial.lean, PowerLift.lean, PowerSharp.lean, PowerMain.lean | `Power.transfer`, `Power.Local.good`, `Power.canonical`, `Power.Good.unique_le`, `Power.Local.sharp` |
| Least periods | PowerPeriod.lean, PowerArithmetic.lean, PowerCoefficients.lean | `Power.periodic_sum_iff`, `Power.C_periodic_iff`, `Power.Local.common_period_iff` |
| Error at every order | PowerMain.lean, PowerOptimal.lean | `Power.Local.residual_period`, `Power.optimal`, `Power.optimal_faster` |
| Periods through orders 8 and 9 | DeepSharp.lean | `Power.Local.nine_period` |
| Individual sharpness | DeepSharp.lean | `Deep.progression_jump`, `Deep.individual_sharpness`, `Deep.individual_faster` |
| Theorem C | SecondOrderRelative.lean, SecondOrderNine.lean | `SecondOrder.relative_residual`, `ninth_profile`, `ninth_lower`, `eight_target_iff` |
| Theorem D | AllColorsExplicit.lean | `AllColors.explicit_estimate`, `explicit_next`, `coefficient_zero_iff`, `odd_normalized_decay` |
| Analytic input to the nine rows | CircleEstimate.lean, WatsonODE.lean, ColorBridge.lean | `Circle.saddle_estimate`, `Watson.localCoeff_eq`, `Circle.truncation` |
| Combinatorial reduction | Classification.lean, DeepLocalization.lean | `Shape.classification`, `Deep.localization` |
| Finite identities | ProfileRowComplete.lean, DeepRecovery.lean | `verified_rows` and its dependencies |
| Theorem E | DeepPointed.lean, DeepExact.lean | `DeepPointed.largest_count`, `DeepExact.compute`, `DeepExact.correct` |
| Legal-label search | FastExact.lean, FastExactCost.lean | `FastExact.correct`, `FastExact.invocations_eq`, `FastExact.fewer_calls` |
| Gcd classes and progressions | ProgressionGcd.lean, Progression.lean | `Power.modulus_eq`, `Power.Local.prefix_gcd_iff`, `prefix_count`, `nine_lookup`, `nine_count`, `affine_common_period_iff` |
| Joint law | DistributionAllMean.lean, DistributionAll.lean, DistributionObserved.lean | `Power.Local.vector_frequency`, `observed_cluster`, `observed_mean`, `residual_distribution` |
| Growing orders | Diagonal.lean | `Diagonal.simultaneous`, `Diagonal.exists_diagonal` |
| Subgroup completions | Memo.lean, MemoBridge.lean | `Memo.count_nonzero`, `completion_iff`, `split_map`, `count_equiv` |
| Two-slice keys | Reflect.lean, ReflectPack.lean | `Reflect.pack_range`, `pack_eq_iff`, `emit_eq_pack`, `packed_completions`, `packed_split` |
| No-wrap test | TailFast.lean | `Memo.noWrap_bounds`, `count_interval`, `count_coins` |
| Complete prefixes and prime weights | Prefix.lean, PrimePivot.lean | `Prefix.unique_split`, `Prefix.merge`, `Prefix.atom_exact`, `PrimeTies.amalgamate`, `PrimePivot.prime_bin` |

The local coefficient lemmas take a witness of `Power.Local`. Use `Power.Local.good` for the normalized expansion and `Power.canonical` for existence and uniqueness of its coefficients. The independent C++ and Python experiments in [the enumeration note](../enumeration/A002956-enumeration-note.md) test implementations of the reductions. They are outside the Lean proof.

## New results and the rational cutoff

The following table lists the additional declarations in the A002956 namespace.

| File | Result |
|---|---|
| Effective.lean, EffectivePower.lean | Effective.indexOne, indexOne_bounds, lower_index, excess_power, lower_power |
| CoreExplicit.lean | Deep.Saving.failed_explicit |
| CoeffNext.lean, CoeffNextHist.lean, CoeffNextSmall.lean | Deep.colour_vanish, coeff_short, coeff_hist, quadratic_coeff, cubic_coeff |
| SecondOrder.lean | SecondOrder.first_estimate, first_sharp, scale_second |
| Parity.lean, Rounding.lean | Rounding.odd, unbounded, lattice, gap, tolerance, obstruction, accepted, fails, infinitely_often |
| Certificate.lean, WindowCertificate.lean | Certificate.finite_step, envelope, enclosure, absorption, window_bound, certified, onset, transfer, automatic |
| Adaptive.lean | Adaptive.Pass, select, cutoff, finite_bound, table_cast, ratTest_iff, rational, joint |
| ExplicitSize.lean, ExplicitReady.lean | Explicit.gap, Explicit.budget, Explicit.strong, Explicit.ready |
| ExplicitDescent.lean, ExplicitCover.lean | Explicit.rough, Explicit.step, Explicit.envelope, Explicit.subgroup |
| ExplicitDuplicates.lean, ExplicitFixed.lean | Explicit.duplicates, Explicit.finite_cost |
| ExplicitThreshold.lean | Explicit.localization, Explicit.absolute, Explicit.both |
| QuantDefs.lean, QuantScale.lean, QuantContour.lean | Explicit.q_big, Explicit.scale_upper, Explicit.scale_lower, Circle.quant_estimate |
| QuantGaussianUpper.lean, QuantGaussianPoly.lean, QuantGaussian.lean | CircleArc.quant_upper, CircleArc.quant_taylor, CircleArc.quant_estimate |
| QuantBridge.lean, QuantShift.lean, QuantUniform.lean | Explicit.normalized_bound, Explicit.quant_shift, Explicit.uniform, Explicit.short_error |
| QuantNewtonPoly.lean, QuantNewtonTail.lean, QuantNewton.lean | Explicit.Poly.row_le, Explicit.newton_bound |
| QuantRowsBalance.lean, QuantRowsWeight.lean, QuantRowsProfile.lean | Explicit.balance_explicit, Explicit.weight_rows, Explicit.profile_bound |
| QuantRowsSum.lean, QuantRows.lean, QuantCompare.lean | Explicit.sum_profiles, Explicit.quant_rows, Explicit.quant_compare |
| QuantInputs.lean, QuantTheorem.lean | Explicit.partition_lower, Explicit.partition_shift, Explicit.inputs, Explicit.max_absolute, strict_bounds_explicit |
| TrimGeometry.lean, TrimSize.lean, TrimReady.lean | Trim.dichotomy, Trim.ready |
| LowBarrier.lean, TrimBarrier.lean | Low.ready_barrier, Trim.ready_barrier |
| TrimCore.lean, TrimFarPair.lean, TrimDescent.lean, TrimCover.lean, TrimDuplicates.lean | Trim.failed, Trim.far, Trim.subgroup, Trim.duplicates |
| LowScale.lean, LowMark.lean, LowOmission.lean, LowFixedPair.lean, LowFixed.lean | Low.uniform, Low.short_error, Low.marked, Low.omitted_pointwise, Low.part, Low.fixed_cost |
| LowRows*.lean, TrimLocal.lean | Low.rows, Trim.localization, Trim.absolute, Trim.relative, Trim.slack |
| LowOne.lean, LowStable.lean, LowObstruction.lean, LowTransfer.lean, TrimTheorem.lean | Low.stable_eleven, Low.obstruction, Trim.scaled, Trim.demo_range, strict_bounds_reduced |
| Ratio.lean, RatioMasks.lean, RatioCheck.lean | Ratio.prime_weighted, eligible, prune, merge, safe_union, edges_union, obstruction |

For Appendix D, inspect Rounding.infinitely_often. The prime is chosen before the universal quantifier over all caps. Certificate.certified uses Test N n at one input. Certificate.automatic proves eventual success with start n = Nat.sqrt (Nat.sqrt n). Certificate.transfer is conditional on a tail of numerical inequalities. None of these declarations supplies a numerical global threshold. The finite verification conditions involve real inequalities. The Python rational selector below computes a different test, the one in §11.6.

For Appendix E, start with TrimTheorem.lean. The theorem strict_bounds_reduced requires only the displayed size condition. Trim.relative gives the explicit two-sided error estimate and Trim.slack gives the strict factor of four. Trim.localization eliminates all smaller counts. The earlier strict_bounds_explicit and its inputs are retained for comparison. The old and new readiness barriers refer to the proof assumptions, not to the first n with successful estimates.

The [large-input computation](../demo/README.md) and [practical checks](../practical/NOTES.md) run separately. Lean proves the transfer inequality, the stable identity, membership of the example in the range and the general two-formula obstruction. The program outputs, interval enclosures and heuristic extrapolation are outside the axiom audit.

The partition test is executable given a rational table. The Lean table itself uses the mathematical definitions of colored partition counts and stencil coefficients. The bridge to the real formula is proved by Adaptive.table_cast and Adaptive.ratTest_iff. The exact-rational Python calculator supplies a separate implementation of those inputs. The joint test uses classical comparisons of real numbers.

For a small Lean example, put this in a file after building the project and run it with lake env lean. The supplied values are the partition sums at n = 5 through order four. The expected selected order is 3.

```lean
import A002956.Adaptive
open A002956.Adaptive
#eval cutoff (fun k _ => ([28,28,44,44,69] : List ℚ)[k]?.getD 0) (fun _ => 28) (fun _ => 4) 5
```

Run the following from this directory with Python 3.10 or later.

```sh
python3 adaptive.py 5 9 30 43 60 83 99 100 250 500 997 1000 --cap 8
python3 check_adaptive.py
```

The first command reproduces [adaptive-sample.csv](adaptive-sample.csv). The second checks all 250 inputs and nine caps against the original coefficient table using independent partition and totient calculations. The deliberately small inputs exercise both acceptance and rejection. The resulting estimates can be poor at small orders. A fixed cap is useful for testing. For the asymptotic statement the cap must tend to infinity.

## Run the exact recurrence

After building, run the following from this directory. The temporary file is outside the project source tree.

```sh
f=$(mktemp --suffix=.lean)
cat > "$f" <<'LEAN'
import A002956.FastExactCost
#check A002956.FastExact.correct
#eval (List.range 10).map fun k => A002956.FastExact.compute (k+1)
LEAN
lake env lean "$f"
rm "$f"
```

Expected values for orders 1 through 10 are `[1, 2, 4, 7, 15, 20, 48, 65, 119, 166]`. This evaluator is a reference implementation. Its recursion depth is at most 2n and its branching can be large. The proof of correctness covers every positive order and does not rely on the example.

To compare the reference scan with the legal-label recursion, run `bash bench.sh 1 2 10 16 24 28` after the build. The script reports the counts, invocation totals and single-run Lean interpreter times in milliseconds. For n = 28 both methods returned 97,243. Call counts were 3,511,012 and 882,363 respectively. Timings depend on the machine and load. For input n the theorem `FastExact.vectorCount_eq` gives the shifted count a(n+1) − 1 when that indexing convention is needed.

## Independent arithmetic checks

These checks use Python 3.10 or newer and the standard library. They are optional for the Lean build.

```sh
python3 verify_rows.py
python3 check_certificates.py
python3 verify_rows.py --order 8
```

The first program constructs all nine Laurent polynomials, including the support and all 195 nonzero coefficients, and compares them to `Moments.lean`. Its expected output is in `verified-rows.txt`. The second regenerates 16 certificate modules in a temporary directory and compares each file byte for byte with the enclosed source. The last command prints the 25 rational entries by the shortened rule in §8.1. The unparameterized certificate check intentionally retains the original, larger cutoffs. Replace 8 by any nonnegative K for the corresponding table. Time and memory grow quickly with K. The other Python files implement the certificate generation steps. Lean checks the certificates themselves.

From the parent directory, `sha256sum -c SHA256SUMS` checks file integrity on systems with GNU coreutils. To typeset the paper, run `tectonic A002956-preprint.tex` from the paper directory. To typeset the supplement, run `tectonic A002956-reference.tex` in the supplement directory. The supplied PDFs include clickable references and bookmarks.
