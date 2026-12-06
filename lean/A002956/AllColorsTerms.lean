import A002956.WatsonODE
import A002956.CircleArcPoly

namespace A002956.Watson
open Finset
noncomputable section

/-- Identification of the Watson coefficients with the classical finite
product for the Bessel expansion, valid for all colors and all indices. -/
theorem coefficient_formula (g h : ℕ) : coefficient g h = Elementary.term g h 1 := by
  rw [coefficient,localCoeff_eq,←CircleArc.coeff_moment (by norm_num : (0:ℝ)<1) g h]
  rw [mul_one]
  ring

theorem coefficient_div (g h : ℕ) (x : ℝ) :
    coefficient g h / x^h = Elementary.term g h x := by
  rw [coefficient_formula]
  simp only [Elementary.term,mul_one,mul_pow,div_eq_mul_inv,mul_inv_rev]
  ring

theorem series_formula (g d : ℕ) (x : ℝ) :
    series g d x = ∑ h ∈ range (d+1), Elementary.term g h x :=
  sum_congr rfl fun h _ => coefficient_div g h x

theorem nine {g : ℕ} (_hg : g ∈ rows) (x : ℝ) (_hx : 0 < x) :
    series g (degree g) x = Elementary.series g x :=
  series_formula g (degree g) x

end
end A002956.Watson
