import RowAssembly
import WeightedRows
import CapRow

/-! Uniform secondary estimates for the actual positive Bessel correction. -/
namespace A002956.Correction
noncomputable section
open Filter Real Finset ArithmeticLaw

theorem threshold_of_depth {m n : ℕ} (h : (m:ℝ) ≤ (1 / capThreshold) * √(n:ℝ)) :
    capThreshold*m^2 ≤ n := by
  have ht : 1 ≤ capThreshold := by unfold capThreshold; norm_num
  have ht' : (1:ℝ) ≤ capThreshold := by exact_mod_cast ht
  have hp : 0 < (capThreshold:ℝ) := by linarith
  rw [one_div,inv_mul_eq_div] at h
  have h1 := pow_le_pow_left₀ (by positivity : (0:ℝ) ≤ (capThreshold:ℝ)*m)
    ((le_div_iff₀' hp).mp h) 2
  rw [mul_pow,sq_sqrt (by positivity)] at h1
  have h2 := (mul_le_mul_of_nonneg_right (show (capThreshold:ℝ) ≤ (capThreshold:ℝ)^2 by
    nlinarith) (sq_nonneg (m:ℝ))).trans h1
  exact_mod_cast h2

/-- All row hypotheses in AnalyticInputs hold at every sufficiently
small depth simultaneously. No estimates on the counting error occur. -/
theorem secondary_estimates :
    ∃ δ K : ℝ, 0 < δ ∧ 0 < K ∧ ∀ᶠ n : ℕ in atTop, ∀ m : ℕ,
      (m:ℝ) ≤ δ * √(n:ℝ) → 2*m^2 ≤ n ∧
      ∀ g ∈ rows m n, secondaryRow m n g ≤ exp (-(cost n g)/2) ∧
      (24 < g → |log (secondaryRow m n g) + cost n g| ≤ K*rowLoss n g) := by
  obtain ⟨K,hk,he⟩ := weighted_rows
  have hp : 0 < (capThreshold:ℝ) := by unfold capThreshold; positivity
  refine ⟨min (1 / capThreshold) (1 / exp (16*(K+7))), 2*(K+7), by positivity,
    by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop 2,absorb_upper (show 0 < K+7 by positivity)] with n hn ha
  intro m hm
  have hth := threshold_of_depth (hm.trans (mul_le_mul_of_nonneg_right
    (min_le_left _ _) (sqrt_nonneg _)))
  have hs := threshold_small hth
  refine ⟨hs,fun g hg => ?_⟩
  obtain ⟨_,hd,hgm⟩ := row_mem hg
  have hn' : 0 < n := by omega
  have hgr : (g:ℝ) ≤ √(n:ℝ) := by
    apply le_sqrt_of_sq_le
    exact_mod_cast (show g^2 ≤ n by nlinarith)
  have hg' := (mem_small hn').mpr ⟨hd,hgr⟩
  obtain ⟨hu,hl⟩ := he n g hn' hd hgr
  have hupper := sum_upper (K:=K) hn hd (secondaryRow_upper hth hg) hu
  refine ⟨hupper.trans (exp_monotone ?_), fun ht => log_row hn' hs hg ht hk (hl ht) hupper⟩
  have hsmall := ha g hg' ((Nat.cast_le.mpr hgm).trans (hm.trans
    (mul_le_mul_of_nonneg_right (min_le_right _ _) (sqrt_nonneg _))))
  linarith
end
end A002956.Correction
