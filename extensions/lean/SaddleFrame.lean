import SaddleCoordinates

/-! Uniform inequalities at the two square-root factors of a polar saddle. -/
open Real
namespace A002956.Correction.Saddle.Frame
noncomputable section
variable {R g j s t : ℝ} (h : Frame R g j s t)
include h

theorem gp : 0 < g := by linarith [h.size]

theorem rp : 0 < R := h.gp.trans_le h.range

theorem sup : s ≤ 1 := by
  have h0 := h.gp
  have h1 : 0 < j := by linarith [h.idx]
  nlinarith [h.ss,show 0 < 24*j/g by positivity]

theorem tup : t ≤ 1 := by
  have h0 := h.gp
  have h1 := h.rp
  nlinarith [h.tt,show 0 < g^2/(24*R^2) by positivity]

theorem tlo : 1/2 ≤ t := by
  have hr := h.rp
  have hb : g^2/(24*R^2) ≤ 1/24 := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith [(sq_le_sq₀ h.gp.le hr.le).mpr h.range]
  nlinarith [h.tt,h.tpos]

theorem slo (hj : j = 1) : 1/5 ≤ s := by
  have ha : 24*j/g ≤ 24/25 := by
    rw [div_le_iff₀ h.gp, hj]
    linarith [h.size]
  nlinarith [h.ss,h.spos]

theorem ylo : 1 ≤ z*R*s*t := by
  have hg := h.gp
  have hs := h.spos
  have hg2 : 2 ≤ g*s := by
    have hq : 4 ≤ (g*s)^2 := by
      nlinarith only [mul_le_mul_of_nonneg_left h.gap hg.le,h.size]
    nlinarith only [hq,show 0 < g*s by positivity]
  have hh : g*s ≤ z*R*s := by
    exact mul_le_mul_of_nonneg_right (h.range.trans
      (le_mul_of_one_le_left h.rp.le z_bounds.1)) hs.le
  nlinarith only [hg2,hh,mul_le_mul_of_nonneg_right (hg2.trans hh) h.tpos.le,h.tlo]

theorem ylog : log (z*R*s*t) ≤ 1 + log R := by
  have hz : 0 < z := by linarith [z_bounds.1]
  have hr := h.rp
  have hs := h.spos
  have ht := h.tpos
  have hh : z*R*s*t ≤ 2*R := by
    exact (mul_le_of_le_one_right (by positivity) h.tup).trans
      ((mul_le_of_le_one_right (by positivity) h.sup).trans
        (mul_le_mul_of_nonneg_right z_bounds.2 hr.le))
  apply (Real.log_le_log (by positivity) hh).trans
  rw [Real.log_mul (by norm_num) hr.ne']
  linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]

theorem yhi : 2*(z*R*s*t) ≤ 2*z*R - 24*z*R/g*j := by
  have hr := h.rp
  have hz : 0 < z := by linarith [z_bounds.1]
  have ha : 2*s*t ≤ 2 - 24*j/g := by
    nlinarith [h.ss,sq_nonneg (1-s),mul_le_of_le_one_right h.spos.le h.tup]
  convert mul_le_mul_of_nonneg_left ha (show 0 ≤ z*R by positivity) using 1 <;> ring

theorem yfirst (hj : j = 1) :
    2*z*R - 24*z*R/g - 1152*(R/g^2) - 4*(g^2/R) ≤ 2*(z*R*s*t) := by
  have hr := h.rp
  have hg := h.gp
  have hz : 0 < z := by linarith [z_bounds.1]
  have ha : 1-s ≤ 24/g := by
    have hss := h.ss
    rw [hj,mul_one] at hss
    nlinarith [mul_le_of_le_one_right h.spos.le h.sup]
  have hb : 1-t ≤ g^2/(24*R^2) := by
    nlinarith [h.tt,mul_le_of_le_one_right h.tpos.le h.tup]
  have hst : 2 - 24/g - (24/g)^2 - 2*(g^2/(24*R^2)) ≤ 2*s*t := by
    have hss := h.ss
    rw [hj,mul_one] at hss
    nlinarith only [hss, (sq_le_sq₀ (sub_nonneg.mpr h.sup) (by positivity)).mpr ha,
      hb, mul_le_of_le_one_left (sub_nonneg.mpr h.tup) h.sup]
  have he := mul_le_mul_of_nonneg_left hst (show 0 ≤ z*R by positivity)
  rw [show z*R*(2-24/g-(24/g)^2-2*(g^2/(24*R^2))) =
      2*z*R-24*z*R/g-576*z*(R/g^2)-z/12*(g^2/R) by field_simp; ring] at he
  nlinarith only [he,mul_le_mul_of_nonneg_right z_bounds.2
    (show 0 ≤ R/g^2 by positivity),mul_le_mul_of_nonneg_right
      (show z ≤ 48 by linarith [z_bounds.2]) (show 0 ≤ g^2/R by positivity)]

theorem loss (hj : j = 1) :
    (1+(1+g/2+2)^2)/(z*R*s*t) ≤ 20*(g^2/R) := by
  have hr := h.rp
  have hy : R/10 ≤ z*R*s*t := by
    have h1 := le_mul_of_one_le_left hr.le z_bounds.1
    have h2 := mul_le_mul h1 (h.slo hj) (by norm_num) (hr.le.trans h1)
    nlinarith only [mul_le_mul h2 h.tlo (by norm_num) (le_trans (by positivity) h2)]
  have hx : 0 < z*R*s*t := lt_of_lt_of_le zero_lt_one h.ylo
  rw [div_le_iff₀ hx]
  apply le_trans _ (mul_le_mul_of_nonneg_left hy (show 0 ≤ 20*(g^2/R) by positivity))
  rw [show 20*(g^2/R)*(R/10) = 2*g^2 by field_simp; ring]
  nlinarith [h.size]

end
end A002956.Correction.Saddle.Frame
