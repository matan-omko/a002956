import A002956.CircleModel
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Calculus.ParametricIntegral

namespace A002956.Circle
open Complex Set MeasureTheory Filter Topology Metric
noncomputable section

/-- A primitive on the logarithm plane, obtained by integrating over radii. -/
theorem entire_primitive {f : ℂ → ℂ} (hf : Differentiable ℂ f) :
    ∃ F : ℂ → ℂ, ∀ z, HasDerivAt F (f z) z := by
  have hc := hf.continuous
  have hd : Continuous (deriv f) := continuous_iff_continuousAt.mpr
    (fun z => (hf.analyticAt z).deriv.continuousAt)
  let A := fun (z : ℂ) (s : ℝ) => f (s*z) * z
  let B := fun (z : ℂ) (s : ℝ) => deriv f (s*z) * s * z + f (s*z)
  have ac (z : ℂ) : Continuous (A z) := by unfold A; fun_prop
  have bc (z : ℂ) : Continuous (B z) := by unfold B; fun_prop
  refine ⟨fun z => ∫ s in Ioc (0:ℝ) 1, A z s, fun z => ?_⟩
  obtain ⟨M,hM⟩ := ((isCompact_closedBall z 1).prod
    (isCompact_Icc (a:=(0:ℝ)) (b:=1))).exists_bound_of_continuousOn
    (f:=fun p : ℂ × ℝ => B p.1 p.2) (by unfold B; fun_prop)
  have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ:=volume.restrict (Ioc (0:ℝ) 1)) (x₀:=z) (F:=A) (F':=B) (bound:=fun _ => M)
    zero_lt_one (Eventually.of_forall fun u => (ac u).aestronglyMeasurable)
    ((ac z).integrableOn_Icc.mono_set Ioc_subset_Icc_self) (bc z).aestronglyMeasurable
    (by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs u hu
      exact hM (u,s) ⟨ball_subset_closedBall hu, Ioc_subset_Icc_self hs⟩)
    (integrable_const M) (by
      refine Eventually.of_forall fun s u _ => ?_
      simpa [A, B, Function.comp_def] using
        (((hf (s*u)).hasDerivAt.comp u ((hasDerivAt_id' u).const_mul (s:ℂ))).mul
          (hasDerivAt_id' u)))
  have he : (∫ s in (0:ℝ)..1, B z s) = f z := by
    have h0 : (∫ s in (0:ℝ)..1, B z s) = f ((1:ℂ)*z)*1 - f ((0:ℂ)*z)*0 := by
      simpa only [ofReal_zero,ofReal_one] using
        (intervalIntegral.integral_eq_sub_of_hasDerivAt
          (f:=fun s : ℝ => f (s*z)*s) (f':=B z) (fun s _ => by
            have d := ((((hf (s*z)).hasDerivAt.comp (s:ℂ)
              ((hasDerivAt_id' (s:ℂ)).mul_const z)).mul (hasDerivAt_id' (s:ℂ))).comp_ofReal)
            convert d using 1
            simp only [B, Function.comp_apply]
            ring) ((bc z).intervalIntegrable (0:ℝ) 1))
    simpa using h0
  rw [intervalIntegral.integral_of_le zero_le_one] at he
  exact he ▸ h.2

end
end A002956.Circle
