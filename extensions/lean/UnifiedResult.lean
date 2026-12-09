import JointResult
import CompactModel
import StableModel
import Midrange

/-! # Uniform relative recovery from one finite list per observation -/
namespace A002956.Joint
noncomputable section
open Filter Real Minimax Minimax.A002956Result PolarEnvelope
open scoped Topology

/-- This function sees only the arithmetic readings. -/
def bestLast (G : ℕ → ℝ) (s N : ℕ) :=
  _root_.Joint.midrange (observe (Design.design s)) (residualOf G s)
    (lowerC s) (upperC s) N (finish s)

theorem rate_root (D : ℝ) :
    Tendsto (fun s : ℕ => D * √(log (s:ℝ)) / √(s:ℝ)) atTop (𝓝 0) := by
  have h : Tendsto (fun s : ℕ => log (s:ℝ) / (s:ℝ)) atTop (𝓝 0) := by
    simpa only [rpow_one] using (isLittleO_log_rpow_atTop (by norm_num : (0:ℝ) < 1)
      ).tendsto_div_nhds_zero.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  have ht := h.sqrt.const_mul D
  rw [sqrt_zero,mul_zero] at ht
  exact ht.congr' (Eventually.of_forall fun s => by
    dsimp only
    rw [Real.sqrt_div (log_natCast_nonneg _),← mul_div_assoc])

/-- One and the same finite list gives the optimal value to relative
accuracy rate D s, and a final coefficient to twice that accuracy. -/
theorem recovery_of {G : ℕ → ℝ} {C : ℝ} (hC : 0 < C)
    (hg : ∀ s : ℕ, 0 < s → ∀ n : ℕ, 0 < n →
      X n ^ s * |Power.normalized n - G n| ≤ (C * √(s:ℝ))^s) :
      ∃ D : ℝ, 0 < D ∧ ∀ᶠ b : ℕ in atTop, ∀ N : ℕ, 0 < N →
        let s := degree b
        |modelValue G s N / E s N - 1| ≤ rate D s ∧
        ∀ n : ℕ, N ≤ n →
          |Z s n - bestLast G s N (observe (Design.design s) n)| ≤
            (1 + 2 * rate D s) * E s N := by
  obtain ⟨D,hD,hD'⟩ := stable_profile hC hg
  refine ⟨D,hD,?_⟩
  filter_upwards [hD'] with b hb N hN
  let s := degree b
  have hj := (degree_spec b).1.trans_lt (degree_spec b).2
  have ep : 0 < E s N := (sharp_pos (missing_at_jump hj)).trans_le (floor_bound hj hN).1
  constructor
  · have he : |E s N - modelValue G s N| ≤ rate D s * E s N :=
      formula_error hj (hb N hN)
    change |modelValue G s N / E s N - 1| ≤ rate D s
    rw [div_sub_one ep.ne', abs_div, abs_of_pos ep, div_le_iff₀ ep, abs_sub_comm]
    exact he
  · obtain ⟨p,hp,hper⟩ := C_periodic s
    obtain ⟨B,hB⟩ := _root_.Joint.periodic_bound hp hper
    obtain ⟨A,hA⟩ := Z_bounded s
    have hh : ∀ i v r, (∀ j, observe (Design.design s) j = observe (Design.design s) i →
        |v - coeff s j| ≤ 2*r) ↔ v - lowerC s i ≤ 2*r ∧ upperC s i - v ≤ 2*r :=
      fun _ v r => unread_iff hj v r
    intro n hn
    rw [add_mul, one_mul, mul_assoc]
    exact _root_.Joint.midrange_transfer (profile_returns (Design.design_pos s) s)
      hB hh (fun i _ => hA i) (hb N hN) n hn

theorem uniform_recovery :
    ∃ u : ℝ, 0 < u ∧ ∀ δ : ℝ, 0 < δ → δ ≤ u →
      ∃ D : ℝ, 0 < D ∧ ∀ᶠ b : ℕ in atTop, ∀ N : ℕ, 0 < N →
        let s := degree b
        |modelValue (proxy δ) s N / E s N - 1| ≤ rate D s ∧
        ∀ n : ℕ, N ≤ n →
          |Z s n - bestLast (proxy δ) s N (observe (Design.design s) n)| ≤
            (1 + 2 * rate D s) * E s N := by
  obtain ⟨u,hu,h⟩ := proxy_bounds
  refine ⟨u,hu,fun δ hd hd' => ?_⟩
  obtain ⟨C,hC,hg⟩ := h δ hd hd'
  exact recovery_of hC hg

end
end A002956.Joint
