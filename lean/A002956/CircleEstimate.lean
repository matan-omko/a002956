import A002956.CircleArc
import A002956.CircleCoeffHalf
import A002956.CircleCoeffMajor
import A002956.CirclePath
import A002956.CircleMajorIntegral
import A002956.CircleMinorIntegral
import A002956.CircleCombine
import A002956.CircleSaddleError

namespace A002956.Circle
open Real MeasureTheory Filter
noncomputable section

/-- The exact colored partition count equals the central arc contribution
up to an exponentially small error on the saddle scale. -/
theorem saddle_estimate (g : ℕ) (hg : 0 < g) :
    ∃ C δ : ℝ, 0 ≤ C ∧ 0 < δ ∧ ∀ {m : ℕ} {t x : ℝ}, Saddle g m t x →
      |π * partitionPart g m - amp g t * t * arc g x| ≤
        C * amp g t * Real.exp x * Real.exp (-(δ*x)) := by
  obtain ⟨C,hC,he⟩ := major_error g
  have hcg : 0 < c g := by unfold c; positivity
  refine ⟨C + π * (C + 2^g) + 2^g, min (1/4) (1/(105*c g)), by positivity,
    lt_min (by norm_num) (by positivity), ?_⟩
  intro m t x h
  have hc : Continuous (fun θ => (integrand g m t θ).re) :=
    Complex.continuous_re.comp (continuous_kernel g m h.tp)
  have hi := intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable 0 t (μ:=volume)) (hc.intervalIntegrable t π)
  have hp : (∫ θ in (0:ℝ)..π, (integrand g m t θ).re) = π * partitionPart g m :=
    coefficient_half g m h.tp
  rw [← hp,← hi]
  exact combine hC h (major_integral hC h (fun _ h0 ht => he h h0 ht))
    (minor_integral hC h (he h le_rfl h.tp.le)) (contour_estimate h.xp.le)

end
end A002956.Circle
