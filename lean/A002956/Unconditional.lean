import A002956.DeepRecovery
import A002956.LeadingResult

namespace A002956
open Filter Topology Asymptotics Finset

theorem estimates : Estimates := Deep.recover_estimates

theorem absolute_bounds :
    (fun n => actual n - E n) =O[atTop] remainderScale ∧
    (fun n => actual n - F n) =O[atTop] remainderScale :=
  by simpa only [Deep.recover_E,Deep.recover_F,Deep.recover_scale] using
    Deep.expansion 9 (by decide)

/-- Both corrected formulae, their strict targets, and the leading equivalent.
No analytic or finite-certificate hypotheses remain. -/
theorem asymptotic :
    (relError E =O[atTop] rate) ∧ (relError F =O[atTop] rate) ∧
    Target E ∧ Target F ∧ Tendsto (fun n => actual n / Leading.main n) atTop (𝓝 1) := by
  have h := leadingLower_of_localization estimates.localization
  obtain ⟨e,f⟩ := targets_of_estimates estimates
  exact ⟨relative_rate absolute_bounds.1 h,relative_rate absolute_bounds.2 h,
    e,f,leading_of_truncation Circle.truncation⟩

/-- The ordinary partition comparison and the explicit leading term. -/
theorem leading_equivalents :
    (fun n => actual n - scale n) =O[atTop] FirstOrder.quarterScale ∧
    Tendsto (fun n => actual n / scale n) atTop (𝓝 1) ∧
    Tendsto (fun n : ℕ => (a n : ℝ) /
      ((n.totient:ℝ) * Real.exp (Real.pi * Real.sqrt (2*(n:ℝ)/3)) /
        (4 * Real.sqrt 3 * n))) atTop (𝓝 1) :=
  ⟨FirstOrder.first_error Circle.truncation, FirstOrder.partition_ratio Circle.truncation,
    leading_of_truncation Circle.truncation⟩

/-- Explicit relative error rates for the count defined by IsAtom. -/
theorem relative_errors :
    ((fun n => |(a n : ℝ) - E n| / (a n : ℝ)) =O[atTop]
      (fun n : ℕ => 1 / (n:ℝ)^(9/4:ℝ))) ∧
    ((fun n => |(a n : ℝ) - F n| / (a n : ℝ)) =O[atTop]
      (fun n : ℕ => 1 / (n:ℝ)^(9/4:ℝ))) :=
  ⟨asymptotic.1,asymptotic.2.1⟩

/-- A single positive threshold works for both approximations, and the
denominator is positive throughout the asserted range. -/
theorem strict_bounds_unconditional :
    ∃ N : ℕ, 0 < N ∧ ∀ n ≥ N, 0 < a n ∧
      |(a n : ℝ) - E n| / (a n : ℝ) < 1/(n:ℝ)^2 ∧
      |(a n : ℝ) - F n| / (a n : ℝ) < 1/(n:ℝ)^2 := by
  obtain ⟨_,_,⟨i,hi⟩,⟨j,hj⟩,_⟩ := asymptotic
  refine ⟨max i j + 1, Nat.succ_pos _, ?_⟩
  intro n hn
  exact ⟨a_pos (by omega), hi n (by omega), hj n (by omega)⟩

end A002956
