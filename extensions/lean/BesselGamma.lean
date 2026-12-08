import BesselIntegral

/-! # An exact gamma integral for the normalized modified Bessel kernel -/
open MeasureTheory Set Real
noncomputable section
namespace A002956.PositiveStencil

/-- The normalized kernel √(2πz) exp(-z) I_ν(z), with z² = 4dx. -/
def normalizedI (ν d x z : ℝ) : ℝ :=
  √(2*π*z) * exp (-z) * (z/2)^ν / Gamma (ν+1) * kernel ν d x

/-- The weight in the gamma representation, with p = ν-1/2. -/
def gammaWeight (p z y : ℝ) : ℝ :=
  exp (-y) * y^p * (1-y/(2*z))^p

private theorem exp_symm {p : ℝ} (hp : 0 ≤ p) (z : ℝ) :
    (∫ t in Ioo (-1:ℝ) 1, exp (z*t) * (1-t^2)^p) =
      2 * ∫ t in Ioo (0:ℝ) 1, cosh (z*t) * (1-t^2)^p := by
  let f (t : ℝ) := exp (z*t) * (1-t^2)^p
  have hf : Continuous f := by
    apply Continuous.mul (by fun_prop)
    exact Continuous.rpow_const (by fun_prop) (fun _ => Or.inr hp)
  have hg : Continuous (fun t : ℝ => f (-t)) := by fun_prop
  have h := intervalIntegral.integral_comp_neg (a:=0) (b:=1) f
  rw [neg_zero] at h
  change (∫ t in Ioo (-1:ℝ) 1, f t) = _
  rw [← integral_Ioc_eq_integral_Ioo,← intervalIntegral.integral_of_le (by norm_num : (-1:ℝ) ≤ 1),
    ← integral_Ioc_eq_integral_Ioo,← intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 1),
    ← intervalIntegral.integral_add_adjacent_intervals (hf.intervalIntegrable (-1) 0)
      (hf.intervalIntegrable 0 1),← h, ← intervalIntegral.integral_add
      (hg.intervalIntegrable 0 1) (hf.intervalIntegrable 0 1), ← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro t _
  simp only [f,neg_sq,mul_neg,cosh_eq]
  ring

private theorem affine_image {z : ℝ} (hz : 0 < z) :
    (fun t : ℝ => z*(1-t)) '' Ioo (-1:ℝ) 1 = Ioo (0:ℝ) (2*z) := by
  ext y
  constructor
  · rintro ⟨t,⟨ht,ht'⟩,rfl⟩
    exact ⟨by dsimp; nlinarith,by dsimp; nlinarith⟩
  · rintro ⟨hy,hy'⟩
    have hh := (div_lt_iff₀ hz).mpr hy'
    have h₀ : 0 < y/z := by positivity
    refine ⟨1-y/z,⟨by linarith,by linarith⟩,?_⟩
    dsimp
    field_simp

private theorem gamma_subst {p z : ℝ} (hp : 0 ≤ p) (hz : 0 < z) :
    (∫ y in Ioo (0:ℝ) (2*z), gammaWeight p z y) =
      (z * exp (-z) * (z/2)^p) * (2 * ∫ t in Ioo (0:ℝ) 1, cosh (z*t) * (1-t^2)^p) := by
  have hf (x : ℝ) (_ : x ∈ Ioo (-1:ℝ) 1) :
      HasDerivWithinAt (fun t => z*(1-t)) (-z) (Ioo (-1:ℝ) 1) x := by
    simpa using (((hasDerivAt_id' x).const_sub 1).const_mul z).hasDerivWithinAt
      (s := Ioo (-1:ℝ) 1)
  have hi : InjOn (fun t : ℝ => z*(1-t)) (Ioo (-1:ℝ) 1) := by
    intro x _ y _ he
    exact sub_right_injective (mul_left_cancel₀ hz.ne' he)
  have he := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo hf hi (gammaWeight p z)
  rw [affine_image hz] at he
  rw [he,← exp_symm hp,← integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ioo
  intro t ht
  obtain ⟨ht₁,ht₂⟩ := ht
  have ht₃ : 0 ≤ 1-t^2 := by nlinarith
  have ht₄ : 0 ≤ 1-t := by linarith
  have ht₅ : 0 ≤ (1+t)/2 := by linarith
  have ha : 1-z*(1-t)/(2*z) = (1+t)/2 := by field_simp; ring
  have hb : z*(1-t)*((1+t)/2) = z/2*(1-t^2) := by ring
  simp only [smul_eq_mul,abs_neg,abs_of_pos hz,gammaWeight,ha,show -(z*(1-t))= -z+z*t by ring,
    exp_add]
  rw [mul_assoc (exp (-z)*exp (z*t)),← mul_rpow (by positivity) ht₅,hb,
    mul_rpow (by positivity) ht₃]
  ring

theorem normalizedI_gamma {ν d x z : ℝ} (hv : 1/2 ≤ ν) (hd : 0 ≤ d) (hx : 0 ≤ x)
    (hz : 0 < z) (hze : z^2=4*d*x) :
    normalizedI ν d x z =
      (∫ y in Ioo (0:ℝ) (2*z), gammaWeight (ν-1/2) z y) / Gamma (ν+1/2) := by
  have hv₀ : 0 ≤ ν := by linarith
  have h₁ := Gamma_pos_of_pos (by positivity : 0 < ν+1/2)
  have h₂ := Gamma_pos_of_pos (by positivity : 0 < ν+1)
  rw [gamma_subst (sub_nonneg.mpr hv) hz,kernel_cosh hv₀ hd hx hze,normalizedI,
    rpow_sub (by positivity : 0 < z/2),← sqrt_eq_rpow]
  field_simp
  ring_nf
  rw [sq_sqrt hz.le]

end A002956.PositiveStencil
