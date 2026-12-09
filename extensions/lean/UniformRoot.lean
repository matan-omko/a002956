import TiltOpt

/-! Uniform transfer of the first transition profile to a minimax radius. -/
namespace Tilt
open Filter Real
open scoped Topology
noncomputable section

theorem curve_le {L t : ℝ} (hL : 0 < L) : curve L t ≤ L := by
  unfold curve
  split
  · exact le_rfl
  · have he := mul_pos (exp_pos 1) hL
    have hb := Real.add_one_le_exp (t/(exp 1*L) - 1)
    rw [sub_add_cancel] at hb
    have hu := (div_le_iff₀ he).mp hb
    rw [← mul_assoc, ← exp_add, sub_add_cancel, mul_comm _ L] at hu
    rwa [neg_div,Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (exp_pos _)]

private theorem root_control {m : ℕ} {a b d : ℝ} (hm : 1 < m)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hd : 0 ≤ d) (h : a ≤ b + d^m) :
    scale m * a ^ ((m:ℝ)⁻¹) ≤ scale m * b ^ ((m:ℝ)⁻¹) + scale m * d := by
  have hp : 0 ≤ (m:ℝ)⁻¹ := by positivity
  have hq := inv_le_one_of_one_le₀ (show 1 ≤ (m:ℝ) by exact_mod_cast hm.le)
  have hl := (rpow_le_rpow ha h hp).trans (rpow_add_le_add_rpow hb (pow_nonneg hd _) hp hq)
  rw [pow_rpow_inv_natCast hd (by omega : m ≠ 0)] at hl
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left hl (scale_pos hm).le

/-- The bound is uniform even where the target profile becomes small. -/
theorem root_stability {m : ℕ} {E T d f L : ℝ} (hm : 1 < m)
    (hd : 0 ≤ d) (he : 0 ≤ E) (ht : 0 ≤ T)
    (h : |2*E - T| ≤ 2*d^m) (hf : 0 ≤ f) (hf' : f ≤ L) :
    |scale m * E ^ ((m:ℝ)⁻¹) - f| ≤ scale m*d +
      |scale m * T ^ ((m:ℝ)⁻¹) - f| + (1-(1/2:ℝ)^((m:ℝ)⁻¹))*L := by
  let q := (1/2:ℝ)^((m:ℝ)⁻¹)
  have hq : 0 ≤ q := by unfold q; positivity
  have hq' : q ≤ 1 := rpow_le_one (by norm_num) (by norm_num) (by positivity)
  have hqt : q * (scale m * T ^ ((m:ℝ)⁻¹)) = scale m * ((1/2:ℝ)*T)^((m:ℝ)⁻¹) := by
    rw [mul_rpow (by norm_num : (0:ℝ) ≤ 1/2) ht, mul_left_comm]
  have h0 : 0 ≤ (1/2:ℝ)*T := by positivity
  have h1 := root_control hm he h0 hd (by linarith [(abs_le.mp h).2])
  have h2 := root_control hm h0 he hd (by linarith [(abs_le.mp h).1])
  rw [← hqt] at h1 h2
  have h3 := mul_le_mul_of_nonneg_left hf' (sub_nonneg.mpr hq')
  have h4 := mul_le_mul_of_nonneg_right hq'
    (abs_nonneg (scale m * T ^ ((m:ℝ)⁻¹) - f))
  have h5 := mul_le_mul_of_nonneg_left
    (neg_le_abs (scale m * T ^ ((m:ℝ)⁻¹) - f)) hq
  have h6 := mul_le_mul_of_nonneg_left
    (le_abs_self (scale m * T ^ ((m:ℝ)⁻¹) - f)) hq
  change _ ≤ _ + (1-q)*L
  exact abs_le.mpr ⟨by linarith,by linarith [mul_nonneg (sub_nonneg.mpr hq') hf]⟩

end
end Tilt
