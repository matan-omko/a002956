import PrincipalDepth
import PrincipalRow

namespace A002956.Correction
noncomputable section
open Real Filter

theorem principal_exponential :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ : ℝ, 0<δ → δ ≤ δ₀ →
      ∃ ξ : ℝ, 0 < ξ ∧ ∀ᶠ n : ℕ in atTop,
        |principal ⌊δ*√(n:ℝ)⌋₊ n -
          Power.trunc (Power.C Minimax.A002956Result.rows) (⌊δ*√(n:ℝ)⌋₊-1) n| ≤
            exp (-ξ*√(n:ℝ)) :=
  principal_of_row (by positivity : (0:ℝ) ≤ 2*64*972) principal_row

end
end A002956.Correction
