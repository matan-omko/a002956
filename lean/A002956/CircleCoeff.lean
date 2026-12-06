import A002956.CircleCoeffIntegral

namespace A002956.Circle
open Finset Filter Complex MeasureTheory
open scoped Topology
noncomputable section

theorem geoTerm_norm (t θ : ℝ) (j : ℕ) :
    ‖geoTerm t θ j‖ = Real.exp (-((j:ℝ)+1)*t) := by
  simp [geoTerm,Complex.norm_exp,Complex.mul_re]

theorem geoTerm_lt {t : ℝ} (ht : 0<t) (θ : ℝ) (j : ℕ) : ‖geoTerm t θ j‖ < 1 := by
  rw [geoTerm_norm,Real.exp_lt_one_iff]
  exact mul_neg_of_neg_of_pos (neg_lt_zero.mpr (by positivity)) ht

theorem geoTerm_bound {t : ℝ} (ht : 0<t) (θ : ℝ) (j K : ℕ) :
    ‖∑ a ∈ range (K+1), geoTerm t θ j ^ a‖ ≤ (1 - Real.exp (-((j:ℝ)+1)*t))⁻¹ := by
  rw [← geoTerm_norm t θ j]
  apply (norm_sum_le _ _).trans
  simp_rw [norm_pow]
  exact sum_le_hasSum _ (fun _ _ => by positivity)
    (hasSum_geometric_of_lt_one (norm_nonneg _) (geoTerm_lt ht θ j))

theorem truncKernel_bound (g m N K : ℕ) {t : ℝ} (ht : 0<t) (θ : ℝ) :
    ‖truncKernel g m N K t θ‖ ≤
    Real.exp (m*t) * ∏ j ∈ range N, ((1 - Real.exp (-((j:ℝ)+1)*t))⁻¹)^g := by
  rw [truncKernel,norm_mul,norm_prod,Complex.norm_exp]
  have he : ((m:ℂ)*((t:ℂ)+θ*I)).re=(m:ℝ)*t := by simp [Complex.mul_re]
  rw [he]
  refine mul_le_mul_of_nonneg_left (prod_le_prod (fun _ _ => norm_nonneg _) ?_) (by positivity)
  intro j _
  rw [norm_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (geoTerm_bound ht θ j K) g

theorem truncKernel_limit (g m N : ℕ) {t : ℝ} (ht : 0<t) (θ : ℝ) :
    Tendsto (fun K => truncKernel g m N K t θ) atTop
      (𝓝 (Complex.exp ((m:ℂ)*((t:ℂ)+θ*I)) * ∏ j ∈ range N, ((1-geoTerm t θ j)⁻¹)^g)) := by
  unfold truncKernel
  refine tendsto_const_nhds.mul (tendsto_finset_prod _ ?_)
  intro j _
  exact (((hasSum_geometric_of_norm_lt_one (geoTerm_lt ht θ j)).tendsto_sum_nat).comp
    (tendsto_add_atTop_nat 1)).pow g

/-- Exact contour inversion at positive real radius parameter. A cutoff above
the requested coefficient cannot alter the integral. -/
theorem finite_inversion (g m N : ℕ) (hm : m≤N) {t : ℝ} (ht : 0<t) :
    (∫ θ : ℝ in -Real.pi..Real.pi,
      Complex.exp ((m:ℂ) * ((t:ℂ) + θ * Complex.I)) *
        ∏ j ∈ Finset.range N, ((1 - Complex.exp (-((j:ℂ)+1) * ((t:ℂ)+θ*Complex.I)))⁻¹)^g) =
    (2*Real.pi:ℂ)*(partitions g m:ℂ) := by
  let F (K : ℕ) := truncKernel g m N K t
  have he : Tendsto (fun K : ℕ => ∫ θ : ℝ in -Real.pi..Real.pi, F K θ)
      atTop (𝓝 ((2*Real.pi:ℂ)*(partitions g m:ℂ))) := by
    apply Filter.EventuallyEq.tendsto
    filter_upwards [eventually_ge_atTop m] with K hK using partial_integral g m N K hm hK t
  refine tendsto_nhds_unique ?_ he
  refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence (F:=F)
    (fun _ => Real.exp (m*t) * ∏ j ∈ range N, ((1 - Real.exp (-((j:ℝ)+1)*t))⁻¹)^g)
    ?_ ?_ intervalIntegrable_const ?_
  · exact Eventually.of_forall fun K =>
      (show Continuous (F K) by unfold F truncKernel geoTerm; fun_prop).aestronglyMeasurable
  · exact Eventually.of_forall fun K => Eventually.of_forall fun θ _ => truncKernel_bound g m N K ht θ
  · exact Eventually.of_forall fun θ _ => truncKernel_limit g m N ht θ

end
end A002956.Circle
