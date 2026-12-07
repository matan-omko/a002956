import A002956.SignClassification
import A002956.SignSpectrum
import A002956.SignCountingPNT

/-! # Theorems 1.5 and 1.6, consequences using the prime number theorem -/

namespace A002956.Sign
open Filter Topology Pommerening

theorem count_asymptotic :
    Tendsto (fun n : ℕ => (B n : ℝ) / (n / Real.log n)) atTop (𝓝 1) :=
  count_pnt above_iff

theorem excess_asymptotic :
    Tendsto (fun n : ℕ => ((B n : ℝ) - Nat.primeCounting n) /
      (2 * Real.sqrt n / Real.log n)) atTop (𝓝 1) :=
  count_excess above_iff

theorem density_zero :
    Tendsto (fun n : ℕ => (B n : ℝ) / n) atTop (𝓝 0) :=
  count_density above_iff

/-- Density zero even when ties are counted on the positive side, as in the
original question. Thus its proposed inequality fails on a density-one set. -/
theorem weak_density_zero :
    Tendsto (fun n : ℕ => (countUpTo (fun m => m * partitions 1 m ≤ ell m) n : ℝ) / n)
      atTop (𝓝 0) := by
  apply count_density
  filter_upwards [classification] with n h
  simpa only [not_lt, not_and_or, not_not] using not_congr h.2

/-- The original proposed lower bound fails on a set of natural density one. -/
theorem failure_density_one :
    Tendsto (fun n : ℕ =>
      (countUpTo (fun m => ell m < m * partitions 1 m) n : ℝ) / n) atTop (𝓝 1) := by
  simpa only [not_le] using count_compl_density weak_density_zero

/-- Exact set of finite subsequential limits, with strictly increasing indices. -/
theorem limiting_spectrum (x : ℝ) :
    (∃ u : ℕ → ℕ, StrictMono u ∧ Tendsto (fun i => D (u i)) atTop (𝓝 x)) ↔
      x ≤ lam - 2 ∨ x = lam - 1 ∨ x = lam :=
  (strict_subsequence_iff D x).trans
    (spectrum D lam D_primes D_squares D_others
      (semiprime_limit D lam D_asymptotic) A002956.prime_ratio_sequences x)

end A002956.Sign
