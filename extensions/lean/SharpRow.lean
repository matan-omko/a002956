import SharpNorm
import SharpTail
import BlendError

namespace A002956.Power.Gevrey

/-- Uniform Cauchy estimate for the actual local coefficients. The fit
identifies the Taylor coefficient of the degree-d truncation at order d. -/
theorem row_coeff {a : ℕ → ℕ → ℝ} (ha : Local a) {g d L : ℕ}
    (hg : 0 < g) (hL : g + 2*d ≤ L) :
    |a g d| ≤ |Elementary.lead g| * (72000 : ℝ)^L * ((16*(L : ℝ))/Real.sqrt g)^d := by
  have lp : 0 < L := by omega
  have hr : 0 < radius g L := by unfold radius; positivity
  simpa only [radius,inv_div] using
    fit_bound ha hg hr (by positivity : 0 ≤ |Elementary.lead g| * (72000 : ℝ)^L)
      (blend_diff hg hL) (blend_bound hg hL) (blend_error hg)

end A002956.Power.Gevrey
