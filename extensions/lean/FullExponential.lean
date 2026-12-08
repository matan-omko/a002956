import FullNormalize
import SieveAggregate

/-! At every sufficiently small fixed proportional cutoff, the exact
signed count is approximated exponentially well by the positive model. -/
namespace A002956.Correction
open Filter Real
noncomputable section

theorem full_exponential :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ →
      ∃ ξ : ℝ, 0 < ξ ∧ ∀ᶠ n : ℕ in atTop,
        |Power.normalized n - full ⌊δ * √(n:ℝ)⌋₊ n| ≤ exp (-ξ*√(n:ℝ)) :=
  full_exponential_of_transfer GeometricSieve.retained_to_W

end
end A002956.Correction
