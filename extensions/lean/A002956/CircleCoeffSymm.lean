import A002956.CircleModel
import A002956.Asymptotic

namespace A002956.Circle
open Complex MeasureTheory Filter
open scoped ComplexConjugate Topology
noncomputable section

theorem conj_P {z : ℂ} (hz : 0 < z.re) : conj (P z) = P (conj z) := by
  have he (N : ℕ) : conj (partialP N z) = partialP N (conj z) := by
    simp [partialP,map_prod,← Complex.exp_conj]
  have h := (Complex.continuous_conj.tendsto (P z)).comp (tendsto_partialP hz)
  simp only [Function.comp_def,he] at h
  exact tendsto_nhds_unique h (tendsto_partialP (by simpa using hz : 0<(conj z).re))

theorem integrand_neg (g m : ℕ) {t : ℝ} (ht : 0<t) (θ : ℝ) :
    integrand g m t (-θ) = conj (integrand g m t θ) := by
  have hr : 0 < ((t:ℂ) + θ*I).re := by simpa [mul_re] using ht
  simp [integrand,conj_P hr,← Complex.exp_conj]

theorem invert_half (g m : ℕ) {t : ℝ} (ht : 0<t)
    (hc : Continuous (integrand g m t))
    (he : (∫ θ : ℝ in -Real.pi..Real.pi, integrand g m t θ) =
      (2*Real.pi:ℂ)*(partitions g m:ℂ)) :
    (∫ θ : ℝ in (0:ℝ)..Real.pi, (integrand g m t θ).re) = Real.pi * partitionPart g m := by
  let f := fun θ => (integrand g m t θ).re
  have hf : Continuous f := Complex.continuous_re.comp hc
  have hneg (θ : ℝ) : f (-θ) = f θ := by
    simp only [f,integrand_neg g m ht,conj_re]
  have eq := intervalIntegral.integral_comp_neg (a:=0) (b:=Real.pi) f
  simp only [hneg,neg_zero] at eq
  have ha := intervalIntegral.integral_add_adjacent_intervals
    (hf.intervalIntegrable (-Real.pi) 0 (μ:=volume))
    (hf.intervalIntegrable 0 Real.pi)
  have hr : (∫ θ : ℝ in -Real.pi..Real.pi, f θ) =
      (∫ θ : ℝ in -Real.pi..Real.pi, integrand g m t θ).re :=
    Complex.reCLM.intervalIntegral_comp_comm (hc.intervalIntegrable _ _)
  rw [he] at hr
  simp [Complex.mul_re,Complex.mul_im] at hr
  rw [← eq,hr] at ha
  change (∫ θ : ℝ in (0:ℝ)..Real.pi, f θ) = Real.pi * (partitions g m:ℝ)
  rw [← two_mul, mul_assoc] at ha
  exact mul_left_cancel₀ (by norm_num : (2:ℝ)≠0) ha

end
end A002956.Circle
