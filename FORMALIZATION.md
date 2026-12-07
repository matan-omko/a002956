# Formalization map

Lean 4.19.0 with Mathlib v4.19.0. The project statements are in namespace `A002956`; files are under `lean/A002956/`. The formal development indexes orders by L = K + 1 (the article's ℓ). Build instructions are in `lean/VERIFY.md`, the axiom audit transcript in `lean/audit.txt`.

## What the formal statement says

- **Objects.** `IsAtom` and `a` (`Basic.lean`): multiplicities indexed by residues, minimality over every nonzero proper subvector, the singleton zero counted once, unit-related multisets counted separately. Colored partitions: `partitionPart` (the zero index of an array of mass m stands for size m; the empty array is the only partition of zero).
- **Final theorem.** `strict_bounds_reduced` (`TrimTheorem.lean`): for every n ≥ ⌈exp(4,900,200)⌉, a(n) > 0 and max(|a(n) − E(n)|, |a(n) − F(n)|)/a(n) < 1/(4n²). No premise beyond the lower bound on n. The intermediate bound of Theorem 1.3, |a(n) − U(n)|/a(n) ≤ 2 exp(110400) n^(−9/4) for U = E, F, is `Trim.relative` (`TrimLocal.lean`), stated under `Trim.Huge n` (log n ≥ 4,900,200), which `Trim.of_ceiling` derives from the ceiling bound; `Trim.slack` derives the strict bound from it.
- **Axioms.** The audit of 8,637 theorem declarations in 387 modules finds only `propext`, `Classical.choice` and `Quot.sound`.

## Headline statements

| Statement (article numbering) | Lean name | File |
|---|---|---|
| a(n) ~ φ(n)p(n) ~ φ(n)exp(π√(2n/3))/(4√3 n) (Thm 1.1, leading term) | `leading_equivalents` | Unconditional.lean |
| ℓ(n) = a(n) − 1 (singleton zero removed); ℓ(n) + 1 = a(n) for n ≥ 1 | `Pommerening.ell`, `Pommerening.ell_add_one` | Pommerening.lean |
| ℓ(n) = O(n·p(n)) and ℓ(n) = O(exp(π√(2n/3))) | `Pommerening.ell_isBigO`, `Pommerening.ell_isBigO_exp` | Pommerening.lean |
| ℓ(2^r)/(2^r·p(2^r)) → 1/2 | `Pommerening.ell_two_pow_ratio` | Pommerening.lean |
| Eventual sign on every modulus (Thm 1.5) | `Sign.classification` | SignClassification.lean |
| Exact eventual count including a fixed signed constant (Thm 1.5) | `Sign.eventual_count` | SignClassification.lean |
| B(x) and B(x) − π(x) equivalents (Thm 1.5) | `Sign.count_asymptotic`, `Sign.excess_asymptotic` | SignTheorems.lean |
| Densities for >, ≥ and <, respectively (Thm 1.5) | `Sign.density_zero`, `Sign.weak_density_zero`, `Sign.failure_density_one` | SignTheorems.lean |
| All finite limits along strictly increasing subsequences (Thm 1.6) | `Sign.limiting_spectrum` | SignTheorems.lean |
| First correction by n mod 4, sharp (Thm 1.1) | `SecondOrder.first_estimate`, `SecondOrder.first_sharp` | SecondOrder.lean |
| Duplicate unit images of partitions (§1, supp. §1.1) | `Effective.indexOne_bounds`, `Effective.lower_power` | Effective.lean, EffectivePower.lean |
| Expansion at every order K (Thm 1.2) | `Deep.expansion`, `Deep.all_orders` | DeepExpansion.lean, DeepTheorem.lean |
| One coefficient array; c[g,1] = 1; g·c[g,j] ∈ ℤ | `Deep.stable`, `Deep.linear_coeff`, `Deep.den_dvd` | DeepCoefficients.lean, DeepFirst.lean |
| Sharpness at every order, both formulas | `Power.optimal` | PowerOptimal.lean |
| K = 8: Table 1 and the nine-row functions E, F | `Deep.coeff_nine`, `Deep.recover_E`, `Deep.recover_F` | DeepRecovery.lean |
| E, F have relative error O(n^(−9/4)) | `relative_errors` | Unconditional.lean |
| ... and neither is o(n^(−9/4)) | `Deep.individual_sharpness`, `Deep.progression_jump` | DeepSharp.lean |
| One threshold with error < 1/n² (existence) | `strict_bounds_unconditional` | Unconditional.lean |
| Explicit threshold ⌈exp(4,900,200)⌉, error < 1/(4n²) (Thm 1.3) | `strict_bounds_reduced` (a(n) > 0 and < 1/(4n²)); `Trim.relative` (≤ 2e^110400 n^(−9/4)), `Trim.slack` (the step to 1/(4n²)), `Trim.of_ceiling` | TrimTheorem.lean, TrimLocal.lean |
| Eight rows meet 1/n² exactly when 9 ∤ n | `SecondOrder.eight_target_iff` | SecondOrderNine.lean |

## Pommerening's questions (article Corollary 1.4, supplement Corollary P)

Namespace `A002956.Pommerening`, file `Pommerening.lean`. ℓ(n) = a(n) − 1 is the number of indecomposable solutions of x₁ + 2x₂ + ⋯ + (n−1)x_{n−1} ≡ 0 (mod n) (Dixmier–Erdős–Nicolas's F(n), Pommerening's ℓ(n), OEIS A096337).

| Statement | Lean name |
|---|---|
| ℓ(n) = a(n) − 1 (the singleton zero removed) | `ell` (with `ell_add_one`, `ell_cast`) |
| ℓ(n) = O(n p(n)) | `ell_isBigO` |
| ℓ(n) = O(exp(π√(2n/3))) | `ell_isBigO_exp` |
| ℓ(2^r) / (2^r p(2^r)) → 1/2 | `ell_two_pow_ratio` |

Corollary 1.4 answers Questions 2–4. Theorem 1.5 strengthens the negative answer to Question 1 to a classification with no eventual ties. The numerical table gives no proof of a cutoff. The exact count of exceptional small orders, and hence the signed constant C, remain unknown.

The classification and exact count use the order-two expansion and elementary arithmetic. The asymptotic counts and realization of the full ray of limits also use the [bundled prime number theorem](lean/A002956/SignPrimes/PNT/README.md). Lean uses inclusive natural cutoffs. For real x take its floor.

## Proof components

| Statement | Lean name | File |
|---|---|---|
| Localization (Lemma 2.1) and global bound | `Deep.localization`, `Deep.global_bound` | DeepLocalization.lean |
| Newton remainder for a fixed defect | `DeepNewton.exact_at` | DeepNewton.lean |
| Short defect sum; c[1,2], c[1,3] | `Deep.coeff_short`, `Deep.quadratic_coeff`, `Deep.cubic_coeff` | CoeffNext.lean, CoeffNextSmall.lean |
| Periodic expansion (Thm 4.1) | `Power.Local.good`, `Power.canonical` | PowerMain.lean |
| Least period of a weight sum (Lemma 4.2) | `Power.periodic_sum_iff` | PowerArithmetic.lean |
| Least common period; gcd classification | `Power.Local.common_period_iff`, `Power.Local.prefix_gcd_iff` | PowerCoefficients.lean, ProgressionGcd.lean |
| Residual period (sharpness) | `Power.Local.residual_period` | PowerMain.lean |
| Periods on progressions (supp. §11.4) | `Power.Local.affine_common_period_iff` | Progression.lean |
| Joint limiting law (supp. §11.5) | `Power.Local.observed_mean`, `Power.Local.residual_distribution`, `Diagonal.simultaneous` | DistributionObserved.lean, DistributionAll.lean, Diagonal.lean |
| Adaptive order (Prop. 5.1) | `Adaptive.sound`, `Adaptive.rational`, `Adaptive.joint` | Adaptive.lean |
| Rounding obstruction (Prop. 5.2) | `Rounding.odd`, `Rounding.accepted`, `Rounding.infinitely_often` | Parity.lean, Rounding.lean |
| Finite certificate (supp. App. D.2) | `Certificate.certified`, `Certificate.automatic` | WindowCertificate.lean |
| Readiness conditions and their limits (App. B, supp. E.1) | `Trim.ready`, `Trim.ready_barrier`, `Low.ready_barrier` | TrimReady.lean, TrimBarrier.lean, LowBarrier.lean |
| Explicit localization and descent (supp. E.2) | `Trim.localization`, `Trim.failed` | TrimLocal.lean, TrimDescent.lean |
| Omitted and retained terms (supp. E.3–E.4) | `Low.fixed_cost`, `Low.rows`, `Trim.absolute` | LowFixed.lean, LowRows.lean, TrimLocal.lean |
| Scaled formula at 11^k; range check | `Low.stable_eleven`, `Trim.scaled`, `Trim.demo_range` | LowStable.lean, TrimTheorem.lean |
| n²\|E−F\| ≥ E+F precludes 1/n² accuracy | `Low.obstruction` | LowObstruction.lean |

## Exact counting (supplement §12)

| Statement | Lean name | File |
|---|---|---|
| Closing at the largest residue | `DeepPointed.largest_equiv`, `DeepExact.correct` | DeepPointed.lean, DeepExact.lean |
| Branch-at-legal-label recursion and call count | `FastExact.correct`, `FastExact.fewer_calls` | FastExact.lean, FastExactCost.lean |
| Completion theorem; two-slice keys | `Memo.split_map`, `Reflect.packed_split` | Memo.lean, ReflectPack.lean |
| Short suffixes as ordinary partitions | `Memo.count_coins` | TailFast.lean |
| First-gap split and prefix merge | `Prefix.unique_split`, `Prefix.merge` | Prefix.lean |
| Marked-pivot count for primes | `PrimePivot.prime_bin` | PrimePivot.lean |
| Peak-ratio rule and its masks | `Ratio.prime_weighted`, `Ratio.prune`, `Ratio.edges_union` | Ratio.lean, RatioMasks.lean |
| Tie counts do not suffice (p = 43) | `Ratio.obstruction` | RatioCheck.lean |

## Not formalized

Formally proved statements are exactly those in the tables above. The following are outputs of production programs or numerical computations:

- The enumeration programs and the values in `data/values.csv` (method and proofs of the reductions: `enumeration/METHOD.md`, `enumeration/PROOFS.md`). Lean proves the reductions in the "Exact counting" table, not the program outputs. Coverage and verification status are stated in the README from the same CSV.
- The interval computation at n = 11^4,000,000 (`asymptotics/demo/`): its Taylor tail bound, C++/GMP/MPFR code and outputs.
- The obstruction at n = 3,682,113,048,184 and the scale estimate near 7.86 × 10¹⁶ (`asymptotics/practical/`). Neither is a certified onset.
- The sufficient threshold has 2,128,130 digits. The least valid threshold is unknown; the readiness conditions alone force log n > 4,891,820 for this method.

## Open directions

- Lower the sufficient threshold or determine the first uniform onset. A substantial reduction requires changing the readiness assumptions or avoiding that step.
- Investigate corrections that escape the even lattice on prime inputs. Changing only the cap in the current partition selector cannot solve rounding.
- Control how fast the rational order of the adaptive test grows and the work needed to compute it.
- Determine the vanishing pattern of the local Taylor coefficients b[g,j] (supplement §11.2).
