import A002956.CirclePrimitive
import A002956.CircleModelBound
import A002956.CircleSaddle

namespace A002956.Circle
open Complex Set MeasureTheory
noncomputable section

/-- Pull back the model differential by the complex exponential. -/
def liftModel (g : ℕ) (x : ℝ) (u : ℂ) :=
  Complex.exp ((Polar.orderI g : ℂ)*u + (x:ℂ)/2*(Complex.exp u + Complex.exp (-u)))

theorem liftModel_log {w : ℂ} (hw : w ∈ slitPlane) (g : ℕ) (x : ℝ) :
    liftModel g x (Complex.log w) * w⁻¹ = model g x w := by
  have hw0 := slitPlane_ne_zero hw
  unfold liftModel model Polar.orderI
  push_cast
  rw [Complex.exp_neg, Complex.exp_log hw0, show
    ((g:ℂ) / 2 + 1) * Complex.log w + (x:ℂ) / 2 * (w + w⁻¹) =
    (g:ℂ)/2 * Complex.log w + (x:ℂ) / 2 * (w+w⁻¹) + Complex.log w by ring,
    Complex.exp_add, Complex.exp_log hw0, mul_inv_cancel_right₀ hw0]

theorem liftModel_arc (g : ℕ) (x y : ℝ) :
    (liftModel g x (y*I)).re =
      Real.exp (x * Real.cos y) * Real.cos (Polar.orderI g * y) := by
  have h : Complex.exp (y*I) + Complex.exp (-(y*I)) = (2:ℂ) * Real.cos y := by
    rw [← neg_mul, ← Complex.two_cos, Complex.ofReal_cos]
  unfold liftModel
  rw [h, show (Polar.orderI g:ℂ) * (y*I) + (x:ℂ)/2*(2*Real.cos y) =
    ((x * Real.cos y:ℝ):ℂ) + ((Polar.orderI g * y:ℝ):ℂ)*I by push_cast; ring,
    Complex.exp_add, ← Complex.ofReal_exp, mul_re, Complex.exp_ofReal_mul_I_re]
  simp only [ofReal_re, ofReal_im, zero_mul, sub_zero]

theorem model_cont {g : ℕ} {x : ℝ} {w : ℂ} (hw : w ∈ slitPlane) :
    ContinuousAt (model g x) w := by
  have h1 := (Complex.hasDerivAt_log hw).continuousAt
  have h2 : ContinuousAt (fun u : ℂ => u⁻¹) w :=
    continuousAt_id.inv₀ (slitPlane_ne_zero hw)
  unfold model
  exact ((continuousAt_const.mul h1).add
    (continuousAt_const.mul (continuousAt_id.add h2))).cexp

theorem contour_estimate {g : ℕ} {x : ℝ} (hx : 0 ≤ x) :
    |(∫ y in (0:ℝ)..1, (model g x (1+y*I)).re) - arc g x| ≤
      (2:ℝ)^g * Real.exp (3*x/4) := by
  obtain ⟨F,hF⟩ := entire_primitive (f:=liftModel g x) (by unfold liftModel; fun_prop)
  let G := fun w => F (Complex.log w)
  have hG (w : ℂ) (hw : w ∈ slitPlane) : HasDerivAt G (model g x w) w := by
    rw [← liftModel_log hw]
    exact (hF _).comp w (Complex.hasDerivAt_log hw)
  have v (y : ℝ) : (1+y*I : ℂ) ∈ slitPlane := by simp [mem_slitPlane_iff]
  have u (y : ℝ) : (y+I : ℂ) ∈ slitPlane := by simp [mem_slitPlane_iff]
  have hv : (∫ y in (0:ℝ)..1, (model g x (1+y*I)).re) =
      (G (1+I)*(-I)).re - (F 0*(-I)).re := by
    have hcont : Continuous (fun y : ℝ => (model g x (1+y*I)).re) :=
      continuous_iff_continuousAt.mpr (fun y =>
        Complex.continuous_re.continuousAt.comp ((model_cont (g:=g) (x:=x) (v y)).comp (f:=fun y : ℝ => 1+y*I)
          (by fun_prop)))
    have e := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f:=fun y : ℝ => (G (1+y*I)*(-I)).re) (fun y _ => by
        have d := (((hG _ (v y)).comp (y:ℂ)
          (((hasDerivAt_id' (y:ℂ)).mul_const I).const_add 1)).mul_const (-I)).real_of_complex
        simpa [Function.comp_def, mul_assoc] using d)
      (hcont.intervalIntegrable (0:ℝ) 1)
    simpa [G] using e
  have hh : (∫ y in (0:ℝ)..1, (model g x (y+I)).im) =
      (G (1+I)*(-I)).re - (F ((Real.pi:ℂ)/2*I)*(-I)).re := by
    have hcont : Continuous (fun y : ℝ => (model g x (y+I)).im) :=
      continuous_iff_continuousAt.mpr (fun y =>
        Complex.continuous_im.continuousAt.comp ((model_cont (g:=g) (x:=x) (u y)).comp (f:=fun y : ℝ => y+I)
          (by fun_prop)))
    have e := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f:=fun y : ℝ => (G (y+I)*(-I)).re) (fun y _ => by
        have d := (((hG _ (u y)).comp (y:ℂ)
          ((hasDerivAt_id' (y:ℂ)).add_const I)).mul_const (-I)).real_of_complex
        simpa [Function.comp_def, mul_re] using d)
      (hcont.intervalIntegrable (0:ℝ) 1)
    simpa [G,Complex.log_I] using e
  have ha : arc g x = (F ((Real.pi:ℂ)/2*I)*(-I)).re - (F 0*(-I)).re := by
    have hcont : Continuous (fun y : ℝ =>
        Real.exp (x * Real.cos y) * Real.cos (Polar.orderI g * y)) := by fun_prop
    have e := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f:=fun y : ℝ => (F (y*I)*(-I)).re) (fun y _ => by
        have d := (((hF _).comp (y:ℂ)
          ((hasDerivAt_id' (y:ℂ)).mul_const I)).mul_const (-I)).real_of_complex
        simpa [Function.comp_def, mul_assoc, liftModel_arc] using d)
      (hcont.intervalIntegrable (0:ℝ) (Real.pi/2))
    simpa [arc] using e
  rw [hv,ha,sub_sub_sub_cancel_right,← hh,← Real.norm_eq_abs]
  simpa using intervalIntegral.norm_integral_le_of_norm_le_const (a:=(0:ℝ)) (b:=1)
    (f:=fun y : ℝ => (model g x (y+I)).im) (C:=(2:ℝ)^g * Real.exp (3*x/4))
    (fun y hy => by
      rw [uIoc_of_le zero_le_one] at hy
      rw [Real.norm_eq_abs]
      exact (abs_im_le_norm _).trans (model_horizontal hx (Ioc_subset_Icc_self hy)))

end
end A002956.Circle
