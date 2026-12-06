import A002956.CircleArcTaylor
import A002956.CircleArcGaussian

namespace A002956.CircleArc
open Real MeasureTheory Elementary Finset
noncomputable section

theorem coeff_moment {x : ℝ} (hx : 0<x) (g h : ℕ) :
    coeff g h / (2*x)^h * mom h = term g h x := by
  induction h with
  | zero => simp [coeff,mom_zero,term]
  | succ h ih =>
    rw [Polar.term_succ,←ih,coeff,mom_succ,pow_succ]
    unfold Polar.alpha
    field_simp
    ring

end
end A002956.CircleArc
