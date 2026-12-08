import PolarExpansion

namespace A002956.CircleArc
open Real MeasureTheory
noncomputable section

private theorem sin_multiple (n : ℕ) (y : ℝ) : |sin (n*y)| ≤ n*|sin y| := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ,add_mul,one_mul,sin_add]
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_mul]
    linarith [mul_le_of_le_one_right (abs_nonneg (sin (n*y))) (abs_cos_le_one y),
      mul_le_of_le_one_left (abs_nonneg (sin y)) (abs_cos_le_one (n*y))]

private theorem cos_multiple (n : ℕ) (y : ℝ) :
    1-cos (n*y) ≤ (n:ℝ)^2*(1-cos y) := by
  have h := pow_le_pow_left₀ (abs_nonneg _) (sin_multiple n (y/2)) 2
  rw [mul_pow,sq_abs,sq_abs] at h
  have e (t : ℝ) : 1-cos t = 2*sin (t/2)^2 := by
    have he := Real.cos_two_mul' (t/2)
    rw [show 2*(t/2)=t by ring] at he
    linarith [Real.sin_sq_add_cos_sq (t/2)]
  rw [e,e,show (n:ℝ)*y/2=n*(y/2) by ring]
  linarith

theorem cut_uniform (g : ℕ) {z : ℝ} (hz : 0 ≤ z) :
    |cut g z - 1| ≤ 2*((g:ℝ)+2)^2*z := by
  have hg : 1 ≤ ((g:ℝ)+2)^2 := by nlinarith [Nat.cast_nonneg (α:=ℝ) g]
  by_cases h : z ≤ 1/2
  · let u := Real.sqrt (1-z)
    have hp : 1/2 ≤ u := Real.le_sqrt_of_sq_le (by linarith)
    have hu : u ≤ 1 := Real.sqrt_le_iff.mpr ⟨zero_le_one,by linarith⟩
    have ht : 0 < u := by linarith
    have hs : u^2 = 1-z := Real.sq_sqrt (by linarith)
    have hd : 1-u ≤ z := by nlinarith
    have ea := Real.cos_arccos (show -1 ≤ u by linarith) hu
    have he : ch (g+2) u = cos (((g:ℝ)+2)*arccos u) := by
      simpa only [ea,Nat.cast_add,Nat.cast_ofNat] using ch_cos (g+2) (arccos u)
    have hc := cos_multiple (g+2) (arccos u)
    rw [ea,Nat.cast_add,Nat.cast_ofNat] at hc
    rw [cut,if_pos h,amp,max_eq_left (show 1/2 ≤ 1-z by linarith)]
    change |ch (g+2) u / u - 1| ≤ _
    rw [he,div_sub_one ht.ne',abs_div,abs_of_pos ht,div_le_iff₀ ht]
    have hm := mul_le_mul_of_nonneg_left hd (sq_nonneg ((g:ℝ)+2))
    have hh : ((g:ℝ)+2)^2*z ≤ 2*((g:ℝ)+2)^2*z*u := by
      linarith [mul_le_mul_of_nonneg_left hp (show 0 ≤ ((g:ℝ)+2)^2*z by positivity)]
    apply le_trans _ hh
    rw [abs_le]
    constructor
    · linarith
    · linarith [cos_le_one (((g:ℝ)+2)*arccos u),mul_le_mul_of_nonneg_right hg hz]
  · rw [cut,if_neg h,zero_sub,abs_neg,abs_one]
    linarith [mul_le_mul_of_nonneg_right hg hz]

/-- Uniform control of every rescaled arc on its natural saddle scale. -/
theorem normalized_uniform (g : ℕ) {x : ℝ} (hx : 0 < x) :
    |normalized g x - 1| ≤ ((g:ℝ)+2)^2/(2*x) := by
  have h1 : Integrable (fun s => gauss s * cut g (s^2/(2*x)))
      (volume.restrict (Set.Ioi (0:ℝ))) := (representation g hx).1
  have h2 : Integrable gauss (volume.restrict (Set.Ioi (0:ℝ))) := by
    simpa only [pow_zero,mul_one] using (moment 0).1
  have h3 : Integrable (fun s => gauss s * s^2) (volume.restrict (Set.Ioi (0:ℝ))) := by
    simpa only [pow_one] using (moment 1).1
  have he : (∫ s in Set.Ioi (0:ℝ), gauss s) = 1 := by
    simpa only [pow_zero,mul_one,mom_zero] using (moment 0).2
  have hm : (∫ s in Set.Ioi (0:ℝ), gauss s * s^2) = 1/2 := by
    simpa only [pow_one,mom_succ,mom_zero,Nat.cast_zero,zero_add,mul_one] using (moment (0+1)).2
  rw [(representation g hx).2,← he,← integral_sub h1 h2]
  apply abs_integral_le_integral_abs.trans
  calc
    _ ≤ ∫ s in Set.Ioi (0:ℝ), ((g:ℝ)+2)^2/x * (gauss s * s^2) := by
      apply setIntegral_mono_on ((h1.sub h2).abs) (h3.const_mul _) measurableSet_Ioi
      intro s _
      have hd := gauss_pos s
      change |gauss s * cut g (s^2/(2*x)) - gauss s| ≤ _
      rw [← mul_sub_one,abs_mul,abs_of_pos hd]
      exact (mul_le_mul_of_nonneg_left
        (cut_uniform g (z:=s^2/(2*x)) (by positivity)) hd.le).trans_eq (by ring)
    _ = _ := by rw [integral_const_mul,hm]; ring

theorem normalized_lower (g : ℕ) {x : ℝ} (hx : ((g:ℝ)+2)^2 ≤ x) :
    1/2 ≤ normalized g x := by
  have hp : 0 < x := lt_of_lt_of_le (by positivity) hx
  have hb : ((g:ℝ)+2)^2/(2*x) ≤ 1/2 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  linarith [(abs_le.mp ((normalized_uniform g hp).trans hb)).1]

end
end A002956.CircleArc
