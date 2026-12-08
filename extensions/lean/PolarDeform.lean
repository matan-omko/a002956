import PolarArc

namespace A002956.Circle
open Complex Set MeasureTheory
noncomputable section
variable {g : ℕ} {x u r : ℝ}

def dual (g : ℕ) (x u : ℝ) (w : ℂ) :=
  model g x w * Complex.exp (-((x:ℂ)/2*(1-(u:ℂ)^2))*w⁻¹)

def segment (g : ℕ) (x u r : ℝ) :=
  ∫ y in (0:ℝ)..r, (dual g x u (r+y*I)).re

theorem dual_cont (g : ℕ) (x u : ℝ) (hr : 0 < r) :
    Continuous (fun y : ℝ => (dual g x u (r+y*I)).re) := by
  let f (y : ℝ) := (r:ℂ)+y*I
  have hf : Continuous f := by unfold f; fun_prop
  have hs (y : ℝ) : f y ∈ slitPlane := by simp [f,mem_slitPlane_iff,hr]
  exact continuous_re.comp ((continuous_iff_continuousAt.mpr fun y =>
    (model_cont (g:=g) (x:=x) (hs y)).comp hf.continuousAt).mul
    (Continuous.cexp (continuous_const.mul (hf.inv₀ fun y => slitPlane_ne_zero (hs y)))))

private theorem dual_real (g : ℕ) (x u : ℝ) (hr : 0 < r) :
    (dual g x u r).im = 0 := by
  rw [dual, model,← Complex.ofReal_log hr.le,← Complex.exp_add]
  convert Complex.ofReal_im (Real.exp ((g:ℝ)/2*Real.log r +
    x/2*(r+r⁻¹) + -(x/2*(1-u^2))*r⁻¹)) using 2
  push_cast
  rfl

private theorem dual_diagonal (g : ℕ) (hx : 0 ≤ x) (hu : 0 < u) (hur : u ≤ r)
    (hr : r ≤ 1) :
    ‖dual g x u (r+r*I)‖ ≤ 2^g * Real.exp (3*x/4) := by
  have hp := hu.trans_le hur
  have he : ((r:ℂ)+r*I)⁻¹.re = 1/(2*r) := by
    simp [inv_re,normSq_apply]
    have hn : r*r+r*r ≠ 0 := by positivity
    field_simp
    ring
  have hm := model_bound (g:=g) (w:=(r:ℂ)+r*I) (b:=r+1/(2*r)) hx
    (by simp [mem_slitPlane_iff,hp])
    ((norm_le_abs_re_add_abs_im _).trans (by simp [abs_of_pos hp]; linarith))
    (by rw [he]; simp)
  rw [dual,norm_mul,Complex.norm_exp]
  apply (mul_le_mul_of_nonneg_right hm (Real.exp_pos _).le).trans
  rw [mul_assoc,← Real.exp_add]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [Real.exp_le_exp]
  have he' : (-((x:ℂ)/2*(1-(u:ℂ)^2))*((r:ℂ)+r*I)⁻¹).re =
      -(x/2*(1-u^2))*(1/(2*r)) := by
    rw [← he]
    simp [mul_re,pow_two]
  rw [he']
  have hk : u^2 ≤ r := (sq_le_sq₀ hu.le hp.le |>.mpr hur).trans (by nlinarith)
  field_simp
  rw [div_le_div_iff₀ (by positivity) (by norm_num)]
  nlinarith [mul_le_mul_of_nonneg_left hk hx,
    mul_le_mul_of_nonneg_left (show r^2 ≤ r by nlinarith) hx]

private theorem primitive_dual (g : ℕ) (x u : ℝ) :
    ∃ G : ℂ → ℂ, ∀ w ∈ slitPlane, HasDerivAt G (dual g x u w) w := by
  let f (z : ℂ) := liftModel g x z * Complex.exp (-((x:ℂ)/2*(1-(u:ℂ)^2))*Complex.exp (-z))
  obtain ⟨F,hF⟩ := entire_primitive (f:=f) (by unfold f liftModel; fun_prop)
  refine ⟨fun w => F (Complex.log w), fun w hw => ?_⟩
  have he : f (Complex.log w) * w⁻¹ = dual g x u w := by
    unfold f
    rw [Complex.exp_neg,Complex.exp_log (slitPlane_ne_zero hw),
      mul_right_comm,liftModel_log hw]
    rfl
  rw [← he]
  exact (hF _).comp w (Complex.hasDerivAt_log hw)

/-- Move a vertical segment to the secondary saddle. Only its upper
endpoint contributes to the derivative of the real integral. -/
theorem segment_shift (g : ℕ) (hx : 0 ≤ x) (hu : 0 < u) (hu' : u ≤ 1) :
    |segment g x u 1 - segment g x u u| ≤ 2 * (2^g * Real.exp (3*x/4)) := by
  obtain ⟨G,hG⟩ := primitive_dual g x u
  let A (r : ℝ) := (G (r+r*I)*(-I)).re - (G r*(-I)).re
  let B (r : ℝ) := (dual g x u (r+r*I)*(1+I)*(-I)).re
  have hv (r y : ℝ) (hr : 0 < r) : ((r:ℂ)+y*I) ∈ slitPlane := by
    simp [mem_slitPlane_iff,hr]
  have he (r : ℝ) (hr : 0 < r) : segment g x u r = A r := by
    have e := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f:=fun y : ℝ => (G (r+y*I)*(-I)).re) (fun y _ => by
        have d := (((hG _ (hv r y hr)).comp (y:ℂ)
          (((hasDerivAt_id' (y:ℂ)).mul_const I).const_add (r:ℂ))).mul_const (-I)).real_of_complex
        simpa [Function.comp_def, mul_assoc] using d)
      ((dual_cont g x u hr).intervalIntegrable (0:ℝ) r)
    simpa [segment,A] using e
  have hd (r : ℝ) (hr : r ∈ Icc u 1) : HasDerivWithinAt A (B r) (Icc u 1) r := by
    have hp := hu.trans_le hr.1
    have d := (((hG _ (hv r r hp)).comp (r:ℂ)
      ((hasDerivAt_id' (r:ℂ)).add ((hasDerivAt_id' (r:ℂ)).mul_const I))).mul_const (-I)).real_of_complex
    have d' := ((hG r (by simp [mem_slitPlane_iff,hp])).mul_const (-I)).real_of_complex
    apply HasDerivAt.hasDerivWithinAt
    simpa [A,B,Function.comp_def,dual_real g x u hp] using d.sub d'
  have hb (r : ℝ) (hr : r ∈ Icc u 1) : ‖B r‖ ≤ 2 * (2^g * Real.exp (3*x/4)) := by
    rw [Real.norm_eq_abs]
    apply (Complex.abs_re_le_norm _).trans
    rw [norm_mul,norm_mul,norm_neg,norm_I,mul_one,mul_comm]
    exact mul_le_mul ((norm_add_le _ _).trans (by simp; norm_num))
      (dual_diagonal g hx hu hr.1 hr.2) (by positivity) (by norm_num)
  rw [he 1 zero_lt_one,he u hu,← Real.norm_eq_abs]
  apply (Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hd hb (convex_Icc u 1)
    (left_mem_Icc.mpr hu') (right_mem_Icc.mpr hu')).trans
  rw [Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr hu')]
  exact mul_le_of_le_one_right (by positivity) (by linarith)

private theorem dual_scale (g : ℕ) (x : ℝ) (hu : 0 < u) {w : ℂ} (hw : w ≠ 0) :
    dual g x u (u*w) = ((u^((g:ℝ)/2):ℝ):ℂ) * model g (u*x) w := by
  have hn := Complex.ofReal_ne_zero.mpr hu.ne'
  rw [dual,model,model,Complex.log_ofReal_mul hu hw,Real.rpow_def_of_pos hu,
    Complex.ofReal_exp,← Complex.exp_add,← Complex.exp_add]
  congr 1
  push_cast
  rw [mul_inv_rev]
  have hs : (u:ℂ)^2 * (u:ℂ)⁻¹ = u := by rw [pow_two,mul_assoc,mul_inv_cancel₀ hn,mul_one]
  linear_combination (x:ℂ)/2*w⁻¹ * hs

theorem segment_scale (g : ℕ) (x : ℝ) (hu : 0 < u) :
    segment g x u u = u^(Polar.orderI g) *
      (∫ y in (0:ℝ)..1, (model g (u*x) (1+y*I)).re) := by
  let F (y : ℝ) := (model g (u*x) (1+y*I)).re
  have h (y : ℝ) : (dual g x u (u+y*I)).re = u^((g:ℝ)/2)*F (y/u) := by
    have hn : (1+(y/u:ℝ)*I:ℂ) ≠ 0 := slitPlane_ne_zero (by simp [mem_slitPlane_iff])
    have he : (u:ℂ)+y*I = (u:ℂ)*(1+(y/u:ℝ)*I) := by
      have hnp := Complex.ofReal_ne_zero.mpr hu.ne'
      push_cast
      field_simp
    rw [he,dual_scale g x hu hn]
    simp [F,mul_re]
  unfold segment
  simp_rw [h]
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_comp_div F hu.ne',
    zero_div,div_self hu.ne',smul_eq_mul,Polar.orderI,Real.rpow_add hu,Real.rpow_one,
    mul_assoc]

theorem dual_arc_bound (g : ℕ) (hx : 0 ≤ x) (hu : 0 < u) (hu' : u ≤ 1) :
    |segment g x u 1 - u^(Polar.orderI g)*arc g (u*x)| ≤
      3 * (2^g * Real.exp (3*x/4)) := by
  have h := contour_estimate (g:=g) (mul_nonneg hu.le hx)
  have he : Real.exp (3*(u*x)/4) ≤ Real.exp (3*x/4) :=
    Real.exp_monotone (by linarith [mul_le_of_le_one_left hx hu'])
  have hb : |segment g x u u - u^(Polar.orderI g)*arc g (u*x)| ≤
      2^g * Real.exp (3*x/4) := by
    rw [segment_scale g x hu,← mul_sub,abs_mul,abs_of_nonneg (by positivity : 0 ≤ u^(Polar.orderI g))]
    exact (mul_le_of_le_one_left (abs_nonneg _)
      (Real.rpow_le_one hu.le hu' (by unfold Polar.orderI; positivity))).trans
        (h.trans (mul_le_mul_of_nonneg_left he (by positivity)))
  exact ((abs_sub_le _ _ _).trans
    (add_le_add (segment_shift g hx hu hu') hb)).trans_eq (by ring)

end
end A002956.Circle
