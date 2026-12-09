import Mathlib

namespace Tilt
noncomputable section
def moment (x S : ℕ → ℝ) (m : ℕ) : ℝ :=
  sSup (Set.range (fun n => x n ^ m * S n))
def tail (p : ℕ → ℝ) (N : ℕ) : ℝ := sSup {y | ∃ n, N ≤ n ∧ p n = y}
end
end Tilt
