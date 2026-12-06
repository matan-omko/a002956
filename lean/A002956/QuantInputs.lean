import A002956.QuantUniform
import A002956.QuantCompare

namespace A002956.Explicit
open Real Descent
noncomputable section
variable {n : ℕ}

/-- A single integer, independent of n and of the choice of approximation. -/
def threshold : ℕ := ⌈exp ((10:ℝ)^32)⌉₊

theorem threshold_pos : 0 < threshold := Nat.ceil_pos.mpr (exp_pos _)

theorem range_of_threshold (h : threshold ≤ n) : Range n := by
  have hn : 0 < (n:ℝ) := by exact_mod_cast threshold_pos.trans_le h
  exact (le_log_iff_exp_le hn).mpr (Nat.ceil_le.mp h)

theorem partition_lower (h : Range n) : Lower n :=
  lower_from_arc arcEstimate h

theorem partition_shift (h : Range n) : Shift n :=
  quant_shift h (partition_lower h) (uniform h)

theorem formula_gap (h : Range n) :
    |E n - F n| ≤ exp (10^28) * remainderScale n :=
  quant_compare h (partition_lower h) (short_error arcEstimate h)

theorem row_inputs (h : Range n)
    (he : |Deep.localSum 9 n - E n| ≤ exp (10^28) * remainderScale n) :
    Rows E n ∧ Rows F n := by
  have hr : 0 ≤ remainderScale n := by unfold remainderScale scale rate; positivity
  have hd : 2 * exp (10^28) ≤ H := by
    unfold H
    rw [← le_div_iff₀ (exp_pos _),← exp_sub]
    linarith [add_one_le_exp ((10:ℝ)^30-10^28)]
  have hu := mul_le_mul_of_nonneg_right hd hr
  have hz := mul_nonneg (exp_pos ((10:ℝ)^28)).le hr
  unfold Rows
  constructor
  · linarith only [hu,hz,he]
  · linarith only [hu,he,formula_gap h,abs_sub_le (Deep.localSum 9 n) (E n) (F n)]
end
end A002956.Explicit
