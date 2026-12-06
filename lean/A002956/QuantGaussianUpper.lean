import A002956.Watson
import A002956.WatsonODE

namespace A002956.CircleArc
open Real MeasureTheory Finset Watson
noncomputable section

private theorem cut_upper (g : ℕ) {z : ℝ} (hz : 0 ≤ z) : cut g z ≤ 2 := by
  by_cases hs : z ≤ 1/2
  · let u := √(1-z)
    have hu : 0≤u := sqrt_nonneg _
    have he : u^2 = 1-z := sq_sqrt (by linarith)
    have h1 : u≤1 := by nlinarith
    have h2 : 1/2≤u := by nlinarith
    have hp : 0<u := by linarith
    rw [cut,if_pos hs,amp,max_eq_left (by linarith : (1:ℝ)/2≤1-z)]
    change ch (g+2) u / u ≤ 2
    rw [div_le_iff₀ hp]
    have h := ch_cos (g+2) (arccos u)
    rw [cos_arccos (by linarith) h1] at h
    rw [h]
    exact (cos_le_one _).trans (by linarith)
  · rw [cut,if_neg hs]; norm_num

theorem quant_upper (g : ℕ) {x : ℝ} (hx : 0 < x) : normalized g x ≤ 2 := by
  obtain ⟨hi,he⟩ := representation g hx
  rw [he]
  calc
    _ ≤ ∫ s in Set.Ioi (0:ℝ), 2 * (gauss s * (s^2)^0) := by
      apply setIntegral_mono_on hi (Integrable.const_mul (moment 0).1 _) measurableSet_Ioi
      intro s _
      rw [pow_zero,mul_one,mul_comm (2:ℝ) (gauss s)]
      exact mul_le_mul_of_nonneg_left (cut_upper g (z:=s^2/(2*x)) (by positivity)) (gauss_pos _).le
    _ = _ := by rw [integral_const_mul,(moment 0).2,mom_zero,mul_one]

end
end A002956.CircleArc
