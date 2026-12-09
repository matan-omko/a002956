import BalancedRate
import DescentBound
import FullExponential

/-! # One positive divisor model at every budget

An exponentially accurate approximation to the normalized count gives
simultaneous bounds on the scaled perturbation at every order. The model
below depends only on the input and a fixed choice of cutoff proportion.
-/

namespace A002956.Joint
noncomputable section
open Filter Real PolarEnvelope

theorem exponential_moments {d : ℕ → ℝ} {ξ : ℝ} (hξ : 0 < ξ)
    (hd : ∀ᶠ n : ℕ in atTop, |d n| ≤ exp (-ξ * √(n:ℝ))) :
    ∃ C : ℝ, 0 < C ∧ ∀ s : ℕ, 0 < s → ∀ n : ℕ, 0 < n →
      X n ^ s * |d n| ≤ (C * √(s:ℝ))^s := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp hd
  let f (n : ℕ) := X n * (|d n| + 1)
  have hf (n : ℕ) : 0 ≤ f n := by unfold f X; positivity
  let L := ∑ n ∈ Finset.range N, f n
  let B := √((2*ξ)⁻¹)
  have hb : 0 < B := by unfold B; positivity
  have hB : 1 ≤ 2*ξ*B^2 := by
    rw [show B^2 = (2*ξ)⁻¹ from sq_sqrt (by positivity), mul_inv_cancel₀ (by positivity)]
  have hc : 0 < max B L := hb.trans_le (le_max_left _ _)
  refine ⟨max B L,hc,?_⟩
  intro s hs n hn
  by_cases h : N ≤ n
  · have hu := (hN n h).trans (ArithmeticLaw.exp_absorbed (by positivity) hs hb hB)
    have he : X n * (B * √((s:ℝ) / √(n:ℝ))) = B * √(s:ℝ) := by
      rw [X, sqrt_div (by positivity)]
      have : 0 < √(√(n:ℝ)) := by positivity
      field_simp
    apply (mul_le_mul_of_nonneg_left hu (show 0 ≤ X n ^ s by unfold X; positivity)).trans
    rw [← mul_pow,he]
    exact pow_le_pow_left₀ (by positivity)
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)) _
  · have hl : f n ≤ L :=
      Finset.single_le_sum (f := f) (fun i _ => hf i) (Finset.mem_range.mpr (lt_of_not_ge h))
    have hs' : 1 ≤ √(s:ℝ) := one_le_sqrt.mpr (by exact_mod_cast hs)
    have hu : |d n| ≤ (|d n| + 1)^s :=
      (le_add_of_nonneg_right zero_le_one).trans
        (le_self_pow₀ (le_add_of_nonneg_left (abs_nonneg _)) hs.ne')
    apply (mul_le_mul_of_nonneg_left hu (show 0 ≤ X n ^ s by unfold X; positivity)).trans
    rw [← mul_pow]
    exact pow_le_pow_left₀ (hf n)
      ((hl.trans (le_max_right B L)).trans (le_mul_of_one_le_right hc.le hs')) _

def proxy (δ : ℝ) (n : ℕ) := Correction.full ⌊δ * √(n:ℝ)⌋₊ n

theorem proxy_bounds :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ →
      ∃ C : ℝ, 0 < C ∧ ∀ s : ℕ, 0 < s → ∀ n : ℕ, 0 < n →
        X n ^ s * |Power.normalized n - proxy δ n| ≤ (C * √(s:ℝ))^s := by
  obtain ⟨δ₀,hδ₀,h⟩ := Correction.full_exponential
  refine ⟨δ₀,hδ₀,fun δ hδ hδ' => ?_⟩
  obtain ⟨ξ,hξ,hd⟩ := h δ hδ hδ'
  exact exponential_moments (d := fun n => Power.normalized n - proxy δ n) hξ hd

end
end A002956.Joint
