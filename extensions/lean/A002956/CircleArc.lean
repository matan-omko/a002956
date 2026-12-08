import A002956.CircleArcChange
import A002956.CircleArcPoly

namespace A002956.CircleArc
open Real MeasureTheory Elementary
noncomputable section

/-- The saddle substitution converts the positive half-arc to a Gaussian
integral with a bounded multiplier supported on s² ≤ x. -/
theorem representation (g : ℕ) {x : ℝ} (hx : 0<x) :
    IntegrableOn (fun s => gauss s * cut g (s^2/(2*x))) (Set.Ioi (0:ℝ)) ∧
    normalized g x = ∫ s in Set.Ioi (0:ℝ), gauss s * cut g (s^2/(2*x)) := by
  let S := Set.Ioc (0:ℝ) √x
  have hm : MeasurableSet S := measurableSet_Ioc
  have hsub : S ⊆ Set.Ioi (0:ℝ) := Set.Ioc_subset_Ioi_self
  have he : Set.EqOn (fun s => gauss s * cut g (s^2/(2*x))) (S.indicator (body g x))
      (Set.Ioi (0:ℝ)) := by
    intro s hs
    have hs' : 0<s := hs
    have hn : s^2/(2*x)≤1/2 ↔ s∈S := by
      rw [div_le_iff₀ (by positivity : 0<2*x),show (1:ℝ)/2*(2*x)=x by ring]
      exact ⟨fun h => ⟨hs',Real.le_sqrt_of_sq_le h⟩,
        fun h => (pow_le_pow_left₀ hs'.le h.2 2).trans_eq (Real.sq_sqrt hx.le)⟩
    by_cases h : s∈S
    · simp only [cut,if_pos (hn.mpr h),Set.indicator_of_mem h,body,arg]
    · simp only [cut,if_neg (mt hn.mp h),Set.indicator,if_neg h,mul_zero]
  rw [integrableOn_congr_fun he measurableSet_Ioi,
    setIntegral_congr_fun measurableSet_Ioi he,integral_indicator hm,
    Measure.restrict_restrict hm,Set.inter_eq_left.mpr hsub]
  have hi : IntegrableOn (body g x) S :=
    (body_continuous g x).integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  exact ⟨(hi.integrable_indicator hm).integrableOn,
    (substitution g hx).trans (intervalIntegral.integral_of_le (sqrt_nonneg _))⟩

end
end A002956.CircleArc
