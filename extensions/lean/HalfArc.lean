import ArcRecurrence
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

namespace A002956.ArcBessel
open Real MeasureTheory
noncomputable section

lemma gamma_half_factor (k : ℕ) :
    Gamma (k+1/2) = √π * ((2*k).factorial:ℝ) / (4^k * (k.factorial:ℝ)) := by
  induction k with
  | zero => simp [-one_div,Real.Gamma_one_half_eq]
  | succ k ih =>
    rw [Nat.cast_succ,add_right_comm,Gamma_add_one (by positivity : (k:ℝ)+1/2 ≠ 0),
      ih,Nat.mul_succ,Nat.factorial_succ (2*k+1),Nat.factorial_succ (2*k),
      Nat.factorial_succ k,pow_succ]
    push_cast
    field_simp
    ring

def multiplier (z : ℝ) := (√(z/2)*√π)⁻¹

lemma sum_neg_half {z : ℝ} (hz : 0 < z) :
    HasSum (term (-(1/2)) z) (multiplier z * cosh z) := by
  apply ((Real.hasSum_cosh z).mul_left (multiplier z)).congr_fun
  intro k
  dsimp only [term,multiplier]
  rw [show -(1/2)+(k:ℝ)+1 = k+1/2 by ring,gamma_half_factor,
    Real.rpow_neg (by positivity),← sqrt_eq_rpow,pow_mul,div_pow]
  field_simp
  ring

lemma sum_pos_half {z : ℝ} (hz : 0 < z) :
    HasSum (term (1/2) z) (multiplier z * sinh z) := by
  apply ((Real.hasSum_sinh z).mul_left (multiplier z)).congr_fun
  intro k
  dsimp only [term,multiplier]
  rw [show 1/2+(k:ℝ) = k+1/2 by ring,Gamma_add_one (by positivity : (k:ℝ)+1/2 ≠ 0),
    gamma_half_factor,← sqrt_eq_rpow,pow_succ z (2*k),pow_mul,div_pow,
    Nat.factorial_succ (2*k)]
  push_cast
  field_simp
  ring_nf
  simp only [Real.sq_sqrt (by positivity : 0 ≤ z), Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  ring

lemma arc_half (z : ℝ) :
    halfArc (1/2) z = √2 * exp z * ∫ x in (0:ℝ)..1, exp (-z*x^2) := by
  have h := intervalIntegral.integral_comp_mul_deriv (a:=0) (b:=π/2)
    (f:=fun θ => √2 * sin (θ/2)) (f':=fun θ => √2 * (cos (θ/2) * (1/2)))
    (g:=fun x => exp (-z*x^2))
    (fun θ _ => ((((hasDerivAt_id' θ).div_const 2).sin).const_mul (√2)))
    (by fun_prop) (by fun_prop)
  have he : √2 * sin (π/2/2) = 1 := by
    rw [show π/2/2=π/4 by ring,sin_pi_div_four,← mul_div_assoc,Real.mul_self_sqrt (by norm_num)]
    norm_num
  simp only [zero_div,sin_zero,mul_zero,he,Function.comp_apply] at h
  rw [halfArc,← h,← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro θ _
  dsimp only
  rw [show 1/2*θ = θ/2 by ring,mul_pow,Real.sq_sqrt (by norm_num),
    show cos θ = 1-2*sin (θ/2)^2 by
      have H := Real.cos_two_mul' (θ/2)
      rw [show (2:ℝ)*(θ/2)=θ by ring] at H
      linarith [Real.sin_sq_add_cos_sq (θ/2)],
    show z*(1-2*sin (θ/2)^2) = z + -z*(2*sin (θ/2)^2) by ring,exp_add]
  ring_nf
  rw [Real.sq_sqrt (by norm_num)]
  ring

lemma gaussian_tail {z : ℝ} (hz : 1 ≤ z) :
    |exp z * (∫ x in (0:ℝ)..1, exp (-z*x^2)) - exp z * (√(π/z)/2)| ≤ 1 := by
  have ht := integrable_exp_neg_mul_sq (show 0 < z by linarith)
  rw [← integral_gaussian_Ioi,intervalIntegral.integral_of_le zero_le_one,
    ← Set.Ioc_union_Ioi_eq_Ioi (zero_le_one : (0:ℝ)≤1),
    setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi ht.integrableOn ht.integrableOn,
    mul_add,show ∀ x y : ℝ, x - (x+y) = -y by intros;ring,abs_neg,
    ← integral_const_mul,abs_of_nonneg (integral_nonneg (fun _ => by positivity))]
  calc
    _ ≤ ∫ x in Set.Ioi (1:ℝ), exp 1 * exp (-x) := by
      refine setIntegral_mono_on (ht.integrableOn.const_mul _) ((integrableOn_exp_neg_Ioi _).const_mul _)
        measurableSet_Ioi ?_
      intro x hx
      change 1 < x at hx
      rw [← exp_add,← exp_add,exp_le_exp]
      have h : 1 ≤ x^2 := by nlinarith
      nlinarith [mul_nonneg (sub_nonneg.mpr hz) (sub_nonneg.mpr h)]
    _ = _ := by rw [integral_const_mul,integral_exp_neg_Ioi,← exp_add,add_neg_cancel,exp_zero]

end
end A002956.ArcBessel
