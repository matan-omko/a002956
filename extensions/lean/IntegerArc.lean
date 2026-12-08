import ArcRecurrence
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series

namespace A002956.ArcBessel
open Real MeasureTheory
noncomputable section

lemma wallis (k : ℕ) :
    (∫ x in (0:ℝ)..π/2, cos x ^ (2*k)) =
      π/2 * ((2*k).factorial:ℝ) / (4^k * (k.factorial:ℝ)^2) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.mul_succ,integral_cos_pow, Real.cos_pi_div_two, zero_pow (by omega),
      Real.sin_zero,mul_zero,zero_mul,sub_zero,zero_div,zero_add,ih,
      Nat.factorial_succ (2*k+1),Nat.factorial_succ (2*k),Nat.factorial_succ k,
      Nat.cast_mul,Nat.cast_succ,Nat.cast_succ,Nat.cast_mul,Nat.cast_succ,pow_succ]
    push_cast
    field_simp
    ring

lemma integrate_hyperbolic {z : ℝ} (a : ℕ) (f : ℝ → ℝ)
    (hf : ∀ y : ℝ, HasSum (fun k : ℕ => y^(2*k+a)/((2*k+a).factorial:ℝ)) (f y)) :
    HasSum (fun k : ℕ => z^(2*k+a) / ((2*k+a).factorial:ℝ) *
      (∫ θ in (0:ℝ)..π/2, cos θ ^ (2*(k+a))))
      (∫ θ in (0:ℝ)..π/2, f (z*cos θ) * cos θ ^ a) := by
  let F := fun k : ℕ => fun θ : ℝ => z^(2*k+a) / ((2*k+a).factorial:ℝ) * cos θ ^ (2*(k+a))
  simp_rw [← intervalIntegral.integral_const_mul]
  apply intervalIntegral.hasSum_integral_of_dominated_convergence (F:=F)
    (fun k _ => |z|^(2*k+a)/((2*k+a).factorial:ℝ))
  · exact fun _ => (by unfold F; fun_prop : Continuous _).aestronglyMeasurable
  · intro k
    filter_upwards with θ _
    simp only [F,Real.norm_eq_abs,abs_mul,abs_div,abs_pow,abs_of_nonneg
      (Nat.cast_nonneg (α:=ℝ) (2*k+a).factorial)]
    exact mul_le_of_le_one_right (by positivity)
      (pow_le_one₀ (abs_nonneg _) (abs_cos_le_one _))
  · exact ae_of_all _ fun θ _ => (hf |z|).summable
  · exact intervalIntegrable_const
  · filter_upwards with θ _
    apply ((hf (z*cos θ)).mul_right (cos θ ^ a)).congr_fun
    intro k
    simp only [F,mul_pow,show 2*(k+a)=2*k+a+a by omega,pow_add]
    ring

lemma base_zero (z : ℝ) :
    π * series 0 z = 2 * (∫ θ in (0:ℝ)..π/2, cosh (z*cos θ)) := by
  have h := (integrate_hyperbolic (z:=z) 0 cosh Real.hasSum_cosh).mul_left 2
  simp only [pow_zero,mul_one,add_zero] at h
  refine ((series_hasSum (z:=z) (ν:=0) le_rfl).mul_left π).unique ?_
  apply h.congr_fun
  intro k
  dsimp only [term]
  rw [wallis,zero_add,Real.Gamma_nat_eq_factorial,rpow_zero,pow_mul,div_pow]
  field_simp
  ring

lemma base_one (z : ℝ) :
    π * series 1 z = 2 * (∫ θ in (0:ℝ)..π/2, sinh (z*cos θ)*cos θ) := by
  have h := (integrate_hyperbolic (z:=z) 1 sinh Real.hasSum_sinh).mul_left 2
  simp only [pow_one] at h
  refine ((series_hasSum (z:=z) (ν:=1) zero_le_one).mul_left π).unique ?_
  apply h.congr_fun
  intro k
  dsimp only [term]
  rw [wallis,show 1+(k:ℝ) = ((k+1:ℕ):ℝ) by push_cast;ring,
    Real.Gamma_nat_eq_factorial,rpow_one,Nat.mul_succ,Nat.factorial_succ (2*k+1),
    Nat.factorial_succ k,
    pow_succ z (2*k),pow_mul,div_pow,pow_succ 4]
  push_cast
  field_simp
  ring

lemma complementary {z : ℝ} (hz : 0 ≤ z) (ν : ℝ) :
    |halfArc ν (-z)| ≤ 2 := by
  rw [← Real.norm_eq_abs,halfArc]
  apply (intervalIntegral.norm_integral_le_of_norm_le_const (C:=1) ?_).trans
  · rw [one_mul,sub_zero,abs_of_pos (by positivity)]
    linarith [Real.pi_lt_four]
  intro θ hθ
  rw [Set.uIoc_of_le (by positivity : (0:ℝ) ≤ π/2)] at hθ
  have hc := cos_nonneg_of_mem_Icc (show θ ∈ Set.Icc (-(π/2)) (π/2) from
    ⟨by linarith [hθ.1,Real.pi_pos],hθ.2⟩)
  rw [Real.norm_eq_abs,abs_mul,abs_of_pos (exp_pos _)]
  exact mul_le_one₀ (exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
    (neg_nonpos.mpr hz) hc)) (abs_nonneg _) (abs_cos_le_one _)

lemma zero_error {z : ℝ} (hz : 0 ≤ z) : |halfArc 0 z - π * series 0 z| ≤ 2 := by
  have he : π * series 0 z = halfArc 0 z + halfArc 0 (-z) := by
    rw [base_zero,halfArc,halfArc,← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
        (Continuous.intervalIntegrable (by fun_prop) _ _)]
    apply intervalIntegral.integral_congr
    intro θ _
    simp only [Real.cosh_eq,zero_mul,cos_zero,mul_one,neg_mul]
    ring
  rw [he,show halfArc 0 z-(halfArc 0 z+halfArc 0 (-z))= -halfArc 0 (-z) by ring,abs_neg]
  exact complementary hz 0

lemma one_error {z : ℝ} (hz : 0 ≤ z) : |halfArc 1 z - π * series 1 z| ≤ 2 := by
  have he : π * series 1 z = halfArc 1 z - halfArc 1 (-z) := by
    rw [base_one,halfArc,halfArc,← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
        (Continuous.intervalIntegrable (by fun_prop) _ _)]
    apply intervalIntegral.integral_congr
    intro θ _
    simp only [Real.sinh_eq,one_mul,neg_mul]
    ring
  rw [he,sub_sub_cancel]
  exact complementary hz 1

end
end A002956.ArcBessel
