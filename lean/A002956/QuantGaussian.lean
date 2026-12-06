import A002956.QuantGaussianPoly

namespace A002956.CircleArc
open Real MeasureTheory Finset Watson
noncomputable section

/-- Uniform across the nine rows and across both sides of the cutoff. -/
theorem quant_taylor {g k : ℕ} (hg : 1 ≤ g) (hG : g ≤ 9) (hk : k = (9-g)/2+1)
    (z : ℝ) (hz : 0 ≤ z) : |cut g z - poly g k z| ≤ 10^6*z^k := by
  by_cases hs : z≤1/2
  · let u := √(1-z)
    have hu : 0≤u := sqrt_nonneg _
    have he : u^2 = 1-z := sq_sqrt (by linarith)
    have h1 : u≤1 := by nlinarith
    have h2 : 1/2≤u := by nlinarith
    have hp : 0<u := by linarith
    have hf := residue_eq hg hG u
    rw [show 1-u^2=z by linarith,←hk] at hf
    rw [cut,if_pos hs,amp,max_eq_left (by linarith : (1:ℝ)/2≤1-z)]
    change |ch (g+2) u/u-poly g k z| ≤ 10^6*z^k
    rw [div_sub' hp.ne',hf,abs_div,abs_of_pos hp,
        abs_mul,abs_of_nonneg (pow_nonneg (sub_nonneg.mpr h1) _),mul_comm,mul_div_right_comm]
    have hh : |residue g u|/u ≤ 10^6 := by
      rw [div_le_iff₀ hp]
      linarith [residue_bound hg hG hu h1]
    exact mul_le_mul hh (pow_le_pow_left₀ (by linarith) (by nlinarith : 1-u≤z) k)
      (pow_nonneg (sub_nonneg.mpr h1) k) (by positivity)
  · have hc := coeff_bound hg hG
    rw [←hk] at hc
    have hb : (∑ h ∈ range k, |localCoeff g h|)*2^k ≤ 10^6 := by
      apply le_trans (mul_le_mul hc
        (pow_le_pow_right₀ (by norm_num : (1:ℝ)≤2) (show k ≤ 5 by omega))
        (by positivity) (by norm_num))
      norm_num
    rw [cut,if_neg hs,zero_sub,abs_neg]
    apply le_trans _ (mul_le_mul_of_nonneg_right hb (pow_nonneg hz _))
    rw [mul_assoc,← mul_pow]
    unfold poly
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    rw [sum_mul]
    apply sum_le_sum
    intro h hh
    rw [abs_mul,abs_of_nonneg (pow_nonneg hz _)]
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    exact (pow_le_pow_left₀ hz (by linarith : z≤2*z) h).trans
      (pow_le_pow_right₀ (by linarith) (mem_range.mp hh).le)

theorem quant_mom {k : ℕ} (hk : k ≤ 5) : mom k ≤ 1000 := by
  interval_cases k <;> norm_num [mom_succ,mom_zero]

theorem quant_estimate {g d : ℕ} (hg : 1 ≤ g) (hG : g ≤ 9)
    (hd : d = (9-g)/2) {x : ℝ} (hx : 0 < x) :
    |normalized g x - Watson.series g d x| ≤ (10:ℝ)^22 / x^(d+1) := by
  let k := d+1
  have hk : k = (9-g)/2+1 := by unfold k; rw [hd]
  have he := quant_taylor hg hG hk
  let C : ℝ := 10^6
  have h1 : Integrable (fun s => gauss s * cut g (s^2/(2*x)))
      (volume.restrict (Set.Ioi (0:ℝ))) := (representation g hx).1
  have h2 : Integrable (fun s => gauss s * poly g (d+1) (s^2/(2*x)))
      (volume.restrict (Set.Ioi (0:ℝ))) := (poly_moment g d hx).1
  have h3 : Integrable (fun s => gauss s * (s^2)^k)
      (volume.restrict (Set.Ioi (0:ℝ))) := (moment k).1
  rw [(representation g hx).2,← (poly_moment g d hx).2,← integral_sub h1 h2]
  apply abs_integral_le_integral_abs.trans
  calc
    _ ≤ ∫ s in Set.Ioi (0:ℝ), C/(2*x)^k * (gauss s * (s^2)^k) := by
      apply setIntegral_mono_on ((h1.sub h2).abs) (h3.const_mul _) measurableSet_Ioi
      intro s _
      have hp := gauss_pos s
      change |gauss s * cut g (s^2/(2*x)) - gauss s * poly g (d+1) (s^2/(2*x))| ≤ _
      rw [←mul_sub,abs_mul,abs_of_pos hp]
      apply (mul_le_mul_of_nonneg_left (he (s^2/(2*x)) (by positivity)) hp.le).trans_eq
      rw [div_pow]
      unfold k C
      ring
    _ = (C*mom k/2^k)/x^(d+1) := by
      rw [integral_const_mul,(moment k).2,mul_pow]; unfold k; ring
    _ ≤ _ := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      rw [div_le_iff₀ (by positivity)]
      unfold C
      linarith [quant_mom (show k ≤ 5 by omega), one_le_pow₀ (by norm_num : (1:ℝ)≤2) (n:=k)]

end
end A002956.CircleArc
