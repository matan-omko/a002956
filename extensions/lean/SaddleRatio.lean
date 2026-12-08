import SaddleFrame

/-! The first polar exponent absorbs the Euler entropy of the entire row. -/
open Real
namespace A002956.Correction.Saddle.Frame
noncomputable section

private theorem log_lower {x d : ℝ} (hx : 0 < x) (hx' : x ≤ 1) (hd : 1 ≤ d*x) :
    -log x ≤ d*(1-x^2) := by
  have he := Real.log_le_sub_one_of_pos (inv_pos.mpr hx)
  rw [Real.log_inv] at he
  have hdx : x⁻¹ ≤ d := by rw [inv_le_iff_one_le_mul₀ hx]; exact hd
  have hd0 := (inv_pos.mpr hx).trans_le hdx
  calc
    -log x ≤ x⁻¹-1 := he
    _ = x⁻¹*(1-x) := by rw [mul_sub,mul_one,inv_mul_cancel₀ hx.ne']
    _ ≤ d*(1-x^2) := mul_le_mul hdx (by nlinarith) (by linarith) hd0.le

variable {R g j s t : ℝ} (h : Frame R g j s t)
include h

theorem ratio_log :
    log (g / (√24*R) * (s/t)) = -log (√24*R/g) + log s - log t := by
  have hr := h.rp
  have hg := h.gp
  rw [log_mul (by positivity) (div_pos h.spos h.tpos).ne',
    log_div hg.ne' (by positivity),log_div (by positivity) hg.ne',
    log_div h.spos.ne' h.tpos.ne']
  ring

theorem ratio_hi :
    (1+g/2)*log (g / (√24*R) * (s/t)) + g/2 * log (√24*R/g) ≤ g^2/R := by
  have hr := h.rp
  have hg := h.gp
  have hx : 1 ≤ √24*R/g := by
    rw [le_div_iff₀ hg, one_mul]
    exact h.range.trans (le_mul_of_one_le_left hr.le (one_le_sqrt.mpr (by norm_num)))
  have hl := log_lower h.tpos h.tup (show 1 ≤ 2*t by linarith [h.tlo])
  rw [h.tt, sub_sub_cancel] at hl
  have hu : (1+g/2)*(2*(g^2/(24*R^2))) ≤ g^2/R := by
    rw [show (1+g/2)*(2*(g^2/(24*R^2))) = ((2+g)/(24*R))*(g^2/R) by field_simp; ring]
    exact mul_le_of_le_one_left (by positivity) ((div_le_iff₀ (by positivity)).mpr
      (by linarith [h.range,h.size]))
  have hv : log s - log t ≤ 2*(g^2/(24*R^2)) := by
    linarith [Real.log_nonpos h.spos.le h.sup]
  rw [h.ratio_log]
  linarith only [hu,log_nonneg hx,mul_le_mul_of_nonneg_left hv
    (show 0 ≤ 1+g/2 by positivity)]

theorem ratio_lo (hj : j = 1) :
    -125 - log R ≤ (1+g/2)*log (g / (√24*R) * (s/t)) + g/2 * log (√24*R/g) := by
  have hr := h.rp
  have hg := h.gp
  have h0 : √24*R/g ≤ R := by
    rw [div_le_iff₀ hg, mul_comm R]
    apply mul_le_mul_of_nonneg_right _ hr.le
    exact (show √24 ≤ (5:ℝ) by rw [sqrt_le_iff]; norm_num).trans (by linarith [h.size])
  have h1 := log_lower h.spos h.sup (show 1 ≤ 5*s by linarith [h.slo hj])
  rw [h.ss, hj, mul_one, sub_sub_cancel] at h1
  have hl : (1+g/2)*(5*(24/g)) ≤ 125 := by
    field_simp
    rw [div_le_iff₀ (by positivity)]
    linarith [h.size]
  have hv : log t - log s ≤ 5*(24/g) := by
    linarith [Real.log_nonpos h.tpos.le h.tup]
  rw [h.ratio_log]
  linarith only [hl,Real.log_le_log (by positivity) h0,mul_le_mul_of_nonneg_left hv
    (show 0 ≤ 1+g/2 by positivity)]

theorem absorb_entropy :
    4*√g*√j + 2*(z*R*s*t) ≤ 2*z*R - 24*z*R/g + 4*√g + 4*(g^2/R) := by
  have hr := h.rp
  have hg := h.gp
  have hj : 0 ≤ j := by linarith [h.idx]
  have hid : (√j-1)^2 ≤ j-1 := by
    nlinarith [Real.sq_sqrt hj,Real.one_le_sqrt.mpr h.idx]
  have hy : 4*√g*(√j-1) ≤ R/g*(j-1) + 4*(g^2/R) := by
    field_simp
    rw [le_div_iff₀ (by positivity)]
    nlinarith only [sq_nonneg (R*(√j-1)-2*g*√g),
      mul_le_mul_of_nonneg_left hid (sq_nonneg R),
      congrArg (fun x => g^2*x) (Real.sq_sqrt hg.le)]
  have hr' : R/g ≤ 24*z*R/g := div_le_div_of_nonneg_right
    (le_mul_of_one_le_left hr.le (by linarith [z_bounds.1])) hg.le
  linarith only [h.yhi, hy, mul_le_mul_of_nonneg_right hr' (sub_nonneg.mpr h.idx)]

end
end A002956.Correction.Saddle.Frame
