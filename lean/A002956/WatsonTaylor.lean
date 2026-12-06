import A002956.WatsonDefs

namespace A002956.Watson
open Polynomial CircleArc Real Finset
noncomputable section

theorem quotient_step (g h : ℕ) (u : ℝ) :
    (Q g h).eval u - localCoeff g h * u * (1+u)^h =
      (1-u)*(Q g (h+1)).eval u := by
  let p : Polynomial ℝ :=
    C (localCoeff g h) * Polynomial.X * (1+Polynomial.X)^h - Q g h
  have he : p.eval 1 = 0 := by
    simp [p,localCoeff,show (1:ℝ)+1=2 by norm_num]
  have hd := modByMonic_add_div p (monic_X_sub_C 1)
  rw [modByMonic_X_sub_C_eq_C_eval,he,map_zero,zero_add] at hd
  have ha := congrArg (Polynomial.eval u) hd
  change ((Polynomial.X - C 1) * (Q g (h+1))).eval u = p.eval u at ha
  simp only [p,eval_mul,eval_X,eval_C,eval_sub,eval_pow,eval_add,eval_one] at ha
  linear_combination ha

/-- Every step gives an exact polynomial factorization in u. -/
theorem factor (g k : ℕ) (u : ℝ) :
    ch (g+2) u - u*poly g k (1-u^2) = (1-u)^k * (Q g k).eval u := by
  induction k with
  | zero => simp [poly,Q,T_eval]
  | succ k ih =>
    unfold poly at ih ⊢
    rw [sum_range_succ,
      mul_add,← sub_sub,ih,pow_succ (1-u) k,
      show 1-u^2=(1-u)*(1+u) by ring,mul_pow]
    linear_combination (1-u)^k * quotient_step g k u

/-- Uniform Taylor bound valid through the cutoff and on the whole
discarded Gaussian tail. -/
theorem taylor (g k : ℕ) :
    ∃ C : ℝ, 0≤C ∧ ∀ z : ℝ, 0≤z → |cut g z - poly g k z| ≤ C*z^k := by
  have hc : Continuous (fun u => (Q g k).eval u) := (Q g k).continuous
  obtain ⟨C,hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hc.continuousOn (s:=Set.Icc 0 1))
  let D := ∑ h ∈ range k, |localCoeff g h|
  have hd : 0≤D := sum_nonneg (fun _ _ => abs_nonneg _)
  let K := max (2*C) (D*2^k)
  have hk : 0≤K := le_max_of_le_right (by positivity)
  refine ⟨K,hk,?_⟩
  intro z hz
  by_cases hs : z≤1/2
  · let u := √(1-z)
    have hu : 0≤u := sqrt_nonneg _
    have he : u^2 = 1-z := sq_sqrt (by linarith)
    have h1 : u≤1 := by nlinarith
    have h2 : 1/2≤u := by nlinarith
    have hp : 0<u := by linarith
    have h := hC u ⟨hu,h1⟩
    rw [Real.norm_eq_abs] at h
    have hf := factor g k u
    rw [show 1-u^2=z by linarith] at hf
    rw [cut,if_pos hs,amp,max_eq_left (by linarith : (1:ℝ)/2≤1-z)]
    change |ch (g+2) u/u-poly g k z| ≤ K*z^k
    rw [div_sub' hp.ne',hf,abs_div,abs_of_pos hp,
        abs_mul,abs_of_nonneg (pow_nonneg (sub_nonneg.mpr h1) _),mul_comm,mul_div_right_comm]
    have hh : |(Q g k).eval u|/u ≤ K := by
      apply (div_le_iff₀ hp).mpr
      apply h.trans
      exact (show C ≤ K*(1/2) by linarith [show 2*C≤K from le_max_left _ _]).trans
        (mul_le_mul_of_nonneg_left h2 hk)
    exact mul_le_mul hh (pow_le_pow_left₀ (by linarith) (by nlinarith : 1-u≤z) k)
      (pow_nonneg (sub_nonneg.mpr h1) k) hk
  · rw [cut,if_neg hs,zero_sub,abs_neg]
    apply le_trans _ (mul_le_mul_of_nonneg_right (show D*2^k≤K from le_max_right _ _)
      (pow_nonneg hz _))
    rw [mul_assoc,← mul_pow]
    unfold poly D
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    rw [sum_mul]
    apply sum_le_sum
    intro h hh
    rw [abs_mul,abs_of_nonneg (pow_nonneg hz _)]
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    exact (pow_le_pow_left₀ hz (by linarith : z≤2*z) h).trans
      (pow_le_pow_right₀ (by linarith) (mem_range.mp hh).le)

end
end A002956.Watson
