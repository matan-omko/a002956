import A002956.RefinementLimits
import A002956.SecondOrder

namespace A002956.SecondOrder
open Filter Topology Asymptotics Leading.Principal
noncomputable section

/-- The same oscillation holds with the exact ordinary partition count
in the leading term. -/
theorem partition_correction :
    Tendsto (fun n : ℕ => (n:ℝ)^(1/4:ℝ) * (actual n / scale n - 1) - oscillation n)
      atTop (𝓝 0) :=
  first_limit _ (Or.inl rfl)

theorem partition_relative :
    Tendsto (fun n : ℕ => (n:ℝ)^(1/4:ℝ) * relError scale n - oscillation n)
      atTop (𝓝 0) :=
  relative_of_bands leading_equivalents.2.1 partition_correction

theorem main_relative :
    Tendsto (fun n : ℕ => (n:ℝ)^(1/4:ℝ) * relError Leading.main n - oscillation n)
      atTop (𝓝 0) :=
  relative_of_bands (leading_of_truncation Circle.truncation) correction

/-- The signed fluctuations have the same exact endpoints for both leading terms. -/
theorem signed_extrema (f : ℕ → ℝ) (hf : f = scale ∨ f = Leading.main) :
    liminf (fun n : ℕ => (n:ℝ)^(1/4:ℝ) * (actual n/f n-1)) atTop = 0 ∧
    limsup (fun n : ℕ => (n:ℝ)^(1/4:ℝ) * (actual n/f n-1)) atTop = (32/3:ℝ)^(1/4:ℝ) := by
  apply extrema_of_bands
  rcases hf with rfl|rfl
  · exact partition_correction
  · exact correction

/-- These endpoints also hold for the absolute error divided by a(n). -/
theorem relative_extrema (f : ℕ → ℝ) (hf : f = scale ∨ f = Leading.main) :
    liminf (fun n : ℕ => (n:ℝ)^(1/4:ℝ) * relError f n) atTop = 0 ∧
    limsup (fun n : ℕ => (n:ℝ)^(1/4:ℝ) * relError f n) atTop = (32/3:ℝ)^(1/4:ℝ) := by
  apply extrema_of_bands
  rcases hf with rfl|rfl
  · exact partition_relative
  · exact main_relative

/-- Both leading approximations have sharp global exponent 1/4. -/
theorem quarter_sharp (f : ℕ → ℝ) (hf : f = scale ∨ f = Leading.main) {α : ℝ} (hα : 1/4 < α) :
    ¬ relError f =O[atTop] (fun n : ℕ => 1 / (n:ℝ)^α) := by
  refine sharp_of_bands ?_ hα
  rcases hf with rfl|rfl
  · exact partition_relative
  · exact main_relative

end
end A002956.SecondOrder
