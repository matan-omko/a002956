import A002956.CircleProdKernel
import A002956.CircleCoeff

namespace A002956.Circle
open Filter Topology Finset MeasureTheory
noncomputable section

theorem partialP_arc_bound {t : ℝ} (ht : 0<t) :
    ∃ B : ℝ, ∀ᶠ N : ℕ in atTop, ∀ θ ∈ Set.uIcc (-Real.pi) Real.pi,
      ‖partialP N ((t:ℂ)+θ*Complex.I)‖ ≤ B := by
  let v := fun θ : ℝ => (t:ℂ)+θ*Complex.I
  have hc : IsCompact (Set.uIcc (-Real.pi) Real.pi) := isCompact_uIcc
  obtain ⟨C,hC⟩ := hc.exists_bound_of_continuousOn (continuous_P_vertical ht).continuousOn
  have hu := partialP_uniform (hc.image (show Continuous v by unfold v; fun_prop))
    (by rintro _ ⟨θ,_,rfl⟩; simpa [v] using ht)
  refine ⟨C+1,?_⟩
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp hu 1 one_pos] with N hN θ hθ
  have h := hN (v θ) (Set.mem_image_of_mem _ hθ)
  rw [dist_comm,dist_eq_norm_sub] at h
  have he := (norm_sub_norm_le (partialP N (v θ)) (P (v θ))).trans h.le
  exact (sub_le_iff_le_add'.mp he).trans (add_le_add_right (hC θ hθ) _)

/-- Fourier inversion for the full colored partition product. Uniform
convergence on the integration arc gives a common integrable bound. -/
theorem coefficient_inversion (g m : ℕ) {t : ℝ} (ht : 0<t) :
    (∫ θ : ℝ in -Real.pi..Real.pi,
      Complex.exp ((m:ℂ) * ((t:ℂ) + θ * Complex.I)) *
        P ((t:ℂ)+θ*Complex.I)^g) =
    (2*Real.pi:ℂ)*(partitions g m:ℂ) := by
  let F (N : ℕ) (θ : ℝ) :=
    Complex.exp ((m:ℂ)*((t:ℂ)+θ*Complex.I)) * partialP N ((t:ℂ)+θ*Complex.I)^g
  have h : Tendsto (fun N : ℕ => ∫ θ : ℝ in -Real.pi..Real.pi, F N θ)
      atTop (𝓝 ((2*Real.pi:ℂ)*(partitions g m:ℂ))) := by
    apply Filter.EventuallyEq.tendsto
    filter_upwards [eventually_ge_atTop m] with N hN
    simpa only [F,partialP,← Finset.prod_pow] using finite_inversion g m N hN ht
  obtain ⟨B,hB⟩ := partialP_arc_bound ht
  refine tendsto_nhds_unique ?_ h
  refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence (F:=F)
    (fun _ => Real.exp (m*t) * B^g) ?_ ?_ intervalIntegrable_const ?_
  · exact Eventually.of_forall fun N =>
      (show Continuous (F N) from Continuous.mul (by fun_prop)
        ((continuous_partial_vertical N ht).pow g)).aestronglyMeasurable
  · filter_upwards [hB] with N hN
    apply Eventually.of_forall
    intro θ hθ
    have he : ((m:ℂ)*((t:ℂ)+θ*Complex.I)).re=(m:ℝ)*t := by simp [Complex.mul_re]
    unfold F
    rw [norm_mul,norm_pow,Complex.norm_exp,he]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _)
      (hN θ (Set.uIoc_subset_uIcc hθ)) g) (Real.exp_pos _).le
  · exact Eventually.of_forall fun θ _ =>
      tendsto_const_nhds.mul ((tendsto_partialP (by rwa [vertical_re])).pow g)

end
end A002956.Circle
