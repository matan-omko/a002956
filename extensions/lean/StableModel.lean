import BesselProxy
import Discard
import ExplicitTail
import ProfileRates
import Transition
import FiniteOptimum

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

def residualOf (G : ℕ → ℝ) (s n : ℕ) : ℝ :=
  X n ^ s * (G n - ∑ k ∈ Finset.range s, coeff k n * Power.x n ^ k)

def finish (s : ℕ) : ℕ := s^(4*s)
def rate (D : ℝ) (s : ℕ) : ℝ := (D * √(log (s:ℝ)) / √(s:ℝ))^s

def modelValue (G : ℕ → ℝ) (s N : ℕ) :=
  formula s N (finish s) (residualOf G s)

theorem residual_distance (G : ℕ → ℝ) (s n : ℕ) :
    |Z s n - residualOf G s n| = X n ^ s * |Power.normalized n - G n| := by
  unfold Z ArithmeticLaw.residual residualOf coeff
  rw [← mul_sub,sub_sub_sub_cancel_right,abs_mul,abs_of_nonneg
    (pow_nonneg (show 0 ≤ X n from sqrt_nonneg _) _)]

theorem rate_ge {D a : ℝ} {s : ℕ} (ha : 0 ≤ a) (hd : a ≤ D)
    (hs : 1 ≤ log (s:ℝ)) :
    (a / √(s:ℝ))^s ≤ rate D s := by
  apply pow_le_pow_left₀ (by positivity)
  exact div_le_div_of_nonneg_right
    (hd.trans (le_mul_of_one_le_right (ha.trans hd) (Real.one_le_sqrt.mpr hs))) (by positivity)

/-- Compare moment 3s with moment s when the input is past s cubed. -/
private theorem late_model {G : ℕ → ℝ} {C : ℝ} (hc : 0 < C)
    (h : ∀ s : ℕ, 0 < s → ∀ n : ℕ, 0 < n →
      X n ^ s * |Power.normalized n - G n| ≤ (C * √(s:ℝ))^s)
    {s n : ℕ} (hs : 0 < s) (hn : 0 < n) (hn' : s^3 ≤ n) :
    |Z s n - residualOf G s n| ≤
      (48 * (C * √(↑(2+1 : ℕ) : ℝ))^(2+1:ℕ) / √(s:ℝ))^s *
      ((1/48:ℝ)*√(s:ℝ))^s := by
  rw [residual_distance]
  have hx : 0 < X n := by unfold X; positivity
  have ht := profile_blocks hc.le 2 hs hn'
  rw [show (X s)^2 = √(s:ℝ) from sq_sqrt (sqrt_nonneg _)] at ht
  apply le_trans _ ht
  rw [le_div_iff₀ (by positivity : 0 < (X n)^(2*s)),mul_right_comm,← pow_add,
    show s+2*s = (2+1)*s by omega]
  exact h _ (by omega) n hn

/-- The same relative tolerance controls every input of every tail, hence
also every decoder, without a loss of accuracy at the crossover. -/
theorem stable_profile {G : ℕ → ℝ} {C : ℝ} (hc : 0 < C)
    (h : ∀ s : ℕ, 0 < s → ∀ n : ℕ, 0 < n →
      X n ^ s * |Power.normalized n - G n| ≤ (C * √(s:ℝ))^s) :
    ∃ D : ℝ, 0 < D ∧ ∀ᶠ b : ℕ in atTop, ∀ N : ℕ, 0 < N → ∀ n : ℕ, N ≤ n →
      |Z (degree b) n - _root_.Joint.cap (residualOf G (degree b))
        (coeff (degree b)) (finish (degree b)) n| ≤ rate D (degree b) * E (degree b) N := by
  obtain ⟨D,hD,he⟩ := early_root hc.le
  let A := 48 * (C * √(↑(2+1 : ℕ) : ℝ))^(2+1:ℕ)
  let B := max D (max 1 A)
  have hDB : D ≤ B := le_max_left _ _
  have hAB : A ≤ B := (le_max_right _ _).trans (le_max_right _ _)
  have h1B : 1 ≤ B := (le_max_left _ _).trans (le_max_right _ _)
  refine ⟨B,hD.trans_le hDB,?_⟩
  have hl : ∀ᶠ s : ℕ in atTop, 1 ≤ log (s:ℝ) :=
    (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop 1)
  filter_upwards [degree_top.eventually he,degree_top.eventually explicit_late,
    degree_top.eventually hl] with b hb ht hs N hN n hn
  have hj := (degree_spec b).1.trans_lt (degree_spec b).2
  have h0 := degree_pos b
  have hn0 := hN.trans_le hn
  have he0 := E_nonneg (degree b) N
  unfold _root_.Joint.cap
  split
  · by_cases hN' : N ≤ degree b ^ 3
    · rw [residual_distance]
      refine (h _ h0 n hn0).trans ((hb N hN').trans
        (mul_le_mul_of_nonneg_right ?_ he0))
      unfold rate
      exact pow_le_pow_left₀ (by positivity)
        (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hDB (by positivity))
          (by positivity)) _
    · exact (late_model hc h h0 hn0 (by omega)).trans (mul_le_mul
        (rate_ge (a:=A) (by unfold A; positivity) hAB hs) (budget_lower b hN)
        (by positivity) (by unfold rate; have : 0 < B := hD.trans_le hDB; positivity))
  · have hz := ht n (le_of_not_gt ‹¬ n < finish (degree b)›)
    have hp := sharp_pos (missing_at_jump hj)
    have h1 := rate_ge zero_le_one h1B hs
    rw [one_div] at h1
    exact hz.trans (mul_le_mul h1 (floor_bound hj hN).1 hp.le
      ((by positivity : 0 ≤ (√(degree b:ℝ))⁻¹ ^ degree b).trans h1))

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
