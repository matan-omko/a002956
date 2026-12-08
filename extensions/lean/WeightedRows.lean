import PolarLogs

/-! A single uniform constant for the zero-defect terms of all divisors.
The lower bound only needs the first pole. -/
open Real
namespace A002956.Correction
open ArithmeticLaw
noncomputable section

theorem weighted_rows :
    ∃ K : ℝ, 0 < K ∧ ∀ n g : ℕ, 0 < n → g ∣ n → (g:ℝ) ≤ √(n:ℝ) →
      (∀ j : ℕ, 0 < j → 24*j < g → rowWeight n g * zeroTerm n g j ≤
        exp (-cost n g + K * (√(g:ℝ) + (g:ℝ)^2/√(n:ℝ) + log (n:ℝ)))) ∧
      (25 ≤ g → exp (-cost n g - K*rowLoss n g) ≤ rowWeight n g * zeroTerm n g 1) := by
  obtain ⟨C,hC,hk⟩ := kernel_growth
  refine ⟨C+1200, by positivity, fun n g hn hd hg => ?_⟩
  have hg0 := Nat.pos_of_dvd_of_pos hd hn
  have hl : 0 ≤ log (n:ℝ) := log_nonneg (by exact_mod_cast hn)
  have h2 : 0 ≤ (g:ℝ)^2/√(n:ℝ) := by positivity
  constructor
  · intro j hj hp
    apply (weighted_upper hn hd hg hj hp (hk g hg0)).trans
    apply exp_monotone
    linarith only [hl, h2, Real.sqrt_nonneg (g:ℝ), mul_nonneg hC.le h2, mul_nonneg hC.le hl]
  · intro h25
    apply le_trans _ (weighted_lower hn hd hg h25)
    apply exp_monotone
    have hgp : (25:ℝ) ≤ g := by exact_mod_cast h25
    have h0 : (1:ℝ) ≤ log (2*(g:ℝ)) := by
      apply (le_log_iff_exp_le (by positivity)).mpr
      linarith [exp_one_lt_d9]
    have h1 := one_le_mul_of_one_le_of_one_le (one_le_sqrt.mpr (show (1:ℝ) ≤ g by linarith))
      (one_le_pow₀ h0 (n:=5))
    have h3 : 0 ≤ √(n:ℝ)/(g:ℝ)^2 := by positivity
    have h4 : 0 ≤ log (√(n:ℝ)) := by rw [log_sqrt (by positivity)]; positivity
    have h5 : 0 ≤ rowLoss n g := by unfold rowLoss; linarith only [h1,h2,h3,h4]
    have h6 := mul_nonneg hC.le h5
    unfold rowLoss at h6 ⊢
    linarith only [h1,h2,h3,h4,h6]

end
end A002956.Correction
