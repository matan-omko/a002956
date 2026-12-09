import ShortDepth
import ApproxProfile
import Discard
import Transition
import FiniteOptimum

/-! # A sublinear block of new coefficients

The positive secondary term and o(s) more periodic coefficients determine
the whole transition more accurately than any fixed geometric rate. The
window may terminate at D^s when a geometric accuracy has been prescribed.
-/
namespace A002956.Joint
noncomputable section
open Filter Real Minimax Minimax.A002956Result PolarEnvelope

def blockValue (S : ℕ → ℝ) (s N T : ℕ) : ℝ :=
  formula s (max N (s^3)) T (approxProfile S s (shortDepth s))

theorem block_estimate {S : ℕ → ℝ} {C : ℝ} (hC : 0 < C)
    (hz : ∀ s : ℕ, 0 < s → ∀ n, |Z s n - X n ^ s * S n| ≤ (C * √(s:ℝ))^s)
    {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ D : ℝ, 1 < D ∧ ∀ᶠ b : ℕ in atTop, ∀ N : ℕ, 0 < N →
      ∀ T : ℕ, D^(degree b) ≤ (T:ℝ) →
      |E (degree b) N - blockValue S (degree b) N T| ≤ ρ^(degree b) * E (degree b) N := by
  have hp : 0 < ρ/2 := by positivity
  obtain ⟨D,hD,ht⟩ := late_deviation_rate hp
  refine ⟨D,hD,?_⟩
  filter_upwards [degree_top.eventually ht,degree_top.eventually (profile_rate_short hC.le hp),
    degree_top.eventually (discard_prefix hp)] with b hb hr hd N hN T hT
  let s := degree b
  have hs : 0 < s := degree_pos b
  have hj := (degree_spec b).1.trans_lt (degree_spec b).2
  have hl := (floor_bound hj hN).1
  have he : |E s (max N (s^3)) - blockValue S s N T| ≤ (ρ/2)^s * E s N := by
    apply formula_error hj
    intro n hn
    obtain ⟨hnN,hns⟩ := max_le_iff.mp hn
    rw [_root_.Joint.cap]
    split
    · exact ((approxProfile_error hz hs (shortDepth s) (hN.trans_le hnN)).trans
        (hr n hns)).trans (mul_le_mul_of_nonneg_left (budget_lower b hN) (by positivity))
    · have htn : T ≤ n := by omega
      exact (hb n (hT.trans (by exact_mod_cast htn))).trans
        (mul_le_mul_of_nonneg_left hl (by positivity))
  apply (abs_sub_le (E s N) (E s (max N (s^3))) (blockValue S s N T)).trans
  apply (add_le_add (hd N) he).trans
  change (ρ/2)^s * E s N + (ρ/2)^s * E s N ≤ ρ^s * E s N
  rw [← add_mul, ← two_mul,div_pow]
  apply mul_le_mul_of_nonneg_right _ (E_nonneg _ _)
  rw [← mul_div_assoc,div_le_iff₀ (by positivity),mul_comm (ρ^s)]
  exact mul_le_mul_of_nonneg_right (le_self_pow₀ (by norm_num : (1:ℝ) ≤ 2) hs.ne')
    (by positivity)

theorem short_formula :
    ∃ u : ℝ, 0 < u ∧ ∀ δ : ℝ, 0 < δ → δ ≤ u →
      ∀ ρ : ℝ, 0 < ρ → ∃ D : ℝ, 1 < D ∧
        ∀ᶠ b : ℕ in atTop, ∀ N : ℕ, 0 < N → ∀ T : ℕ, D^(degree b) ≤ (T:ℝ) →
          |E (degree b) N - blockValue (reference δ) (degree b) N T| ≤
            ρ^(degree b) * E (degree b) N := by
  obtain ⟨u,hu,h⟩ := reference_bounds
  refine ⟨u,hu,fun δ hd hd' ρ hρ => ?_⟩
  obtain ⟨C,hc,_,hz⟩ := h δ hd hd'
  exact block_estimate hc hz hρ

end
end A002956.Joint
