import RelativeTransfer
import Transition
import FiniteOptimum
import BesselProxy

/-! # A single model for every budget and every tail

A model accurate to Gevrey order one half may replace the count in every
scaled observation problem, including ties between the two scales. The
uniform pointwise error is measured against the optimum of the original
problem. The model itself is independent of the budget.
-/
namespace A002956.Joint
noncomputable section
open Filter Real Minimax Minimax.A002956Result PolarEnvelope
open scoped Topology

def modelValue (G : ℕ → ℝ) (s N : ℕ) :=
  formula s N (finish s) (residualOf G s)

/-- At every sufficiently large order and on every positive tail, it suffices
to normalize by the larger of the minimax error and the elementary scale. -/
theorem stable_all {G : ℕ → ℝ} {C : ℝ} (hc : 0 < C)
    (h : ∀ s : ℕ, 0 < s → ∀ n : ℕ, 0 < n →
      X n ^ s * |Power.normalized n - G n| ≤ (C * √(s:ℝ))^s) :
    ∃ D : ℝ, 0 < D ∧ ∀ᶠ s : ℕ in atTop, ∀ N : ℕ, 0 < N →
      ∀ R : ℝ, E s N ≤ R → (√(s:ℝ)/48)^s ≤ R → ∀ n : ℕ, N ≤ n →
        |Z s n - _root_.Joint.cap (residualOf G s) (coeff s) (finish s) n| ≤ rate D s * R := by
  obtain ⟨D,hD,hp⟩ := pointwise_tail hc h
  exact raw_transfer hD hp

/-- At a budget degree the elementary scale is already bounded by the
minimax error, giving relative accuracy on every positive tail. -/
theorem stable_profile {G : ℕ → ℝ} {C : ℝ} (hc : 0 < C)
    (h : ∀ s : ℕ, 0 < s → ∀ n : ℕ, 0 < n →
      X n ^ s * |Power.normalized n - G n| ≤ (C * √(s:ℝ))^s) :
    ∃ D : ℝ, 0 < D ∧ ∀ᶠ b : ℕ in atTop, ∀ N : ℕ, 0 < N → ∀ n : ℕ, N ≤ n →
      |Z (degree b) n - _root_.Joint.cap (residualOf G (degree b))
        (coeff (degree b)) (finish (degree b)) n| ≤ rate D (degree b) * E (degree b) N := by
  obtain ⟨D,hD,hd⟩ := stable_all hc h
  refine ⟨D,hD,?_⟩
  filter_upwards [degree_top.eventually hd] with b hb N hN
  apply hb N hN _ le_rfl
  simpa only [one_div,inv_mul_eq_div] using budget_lower b hN

theorem stable_formula {G : ℕ → ℝ} {C : ℝ} (hc : 0 < C)
    (h : ∀ s : ℕ, 0 < s → ∀ n : ℕ, 0 < n →
      X n ^ s * |Power.normalized n - G n| ≤ (C * √(s:ℝ))^s) :
    ∃ D : ℝ, 0 < D ∧ ∀ᶠ b : ℕ in atTop, ∀ N : ℕ, 0 < N →
      |E (degree b) N - modelValue G (degree b) N| ≤ rate D (degree b) * E (degree b) N := by
  obtain ⟨D,hD,hd⟩ := stable_profile hc h
  refine ⟨D,hD,?_⟩
  filter_upwards [hd] with b hb N hN
  exact formula_error ((degree_spec b).1.trans_lt (degree_spec b).2) (hb N hN)

theorem bessel_formula :
    ∃ u : ℝ, 0 < u ∧ ∀ δ : ℝ, 0 < δ → δ ≤ u →
      ∃ D : ℝ, 0 < D ∧ ∀ᶠ b : ℕ in atTop, ∀ N : ℕ, 0 < N →
        |E (degree b) N - modelValue (proxy δ) (degree b) N| ≤
          rate D (degree b) * E (degree b) N := by
  obtain ⟨u,hu,h⟩ := proxy_bounds
  refine ⟨u,hu,fun δ hd hd' => ?_⟩
  obtain ⟨C,hc,hp⟩ := h δ hd hd'
  exact stable_formula hc hp

end
end A002956.Joint
