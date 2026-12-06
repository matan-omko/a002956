import A002956.TrimLocal
import A002956.LowTransfer

namespace A002956
open Real Descent
noncomputable section

namespace Trim

theorem of_ceiling {n : ℕ} (hn : ⌈Real.exp (4900200:ℝ)⌉₊ ≤ n) : Huge n := by
  have h : exp 4900200 ≤ (n:ℝ) := Nat.ceil_le.mp hn
  exact (le_log_iff_exp_le (lt_of_lt_of_le (exp_pos _) h)).mpr h

theorem scaled {n : ℕ} (h : Huge n) {x : ℝ}
    (hx : |x - F n/Z n| ≤ (F n/Z n)/(4*(n:ℝ)^2)) :
    |(a n:ℝ) - Z n*x|/(a n:ℝ) < 1/(n:ℝ)^2 :=
  Low.transfer (Nat.cast_pos.mpr (a_pos (Nat.cast_pos.mp h.large.pos))) (zpos n)
    (one_le_pow₀ h.large.one) (slack h (Or.inr rfl)) hx

theorem demo_range : Huge (11^4000000) := by
  unfold Huge
  exact le_trans (by norm_num : (4900200:ℝ)≤9000200) Low.demo_log

end Trim

/-- Both original formulas, with a factor of four in reserve at the reduced threshold. -/
theorem strict_bounds_reduced (n : ℕ) (hn : ⌈Real.exp (4900200:ℝ)⌉₊ ≤ n) :
    0 < a n ∧
      max (|(a n : ℝ) - E n| / (a n : ℝ)) (|(a n : ℝ) - F n| / (a n : ℝ)) <
        1 / (4 * (n:ℝ)^2) := by
  have h := Trim.of_ceiling hn
  exact ⟨a_pos (Nat.cast_pos.mp h.large.pos),
    max_lt (Trim.slack h (Or.inl rfl)) (Trim.slack h (Or.inr rfl))⟩

end
end A002956
