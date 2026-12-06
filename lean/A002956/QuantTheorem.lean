import A002956.QuantInputs
import A002956.QuantRows

namespace A002956
open Real
noncomputable section

namespace Explicit
variable {n : ℕ}

/-- The four analytic estimates of Appendix E hold together in the stated range. -/
theorem inputs (h : Range n) :
    Lower n ∧ Shift n ∧ Rows E n ∧ Rows F n :=
  ⟨partition_lower h, partition_shift h, row_inputs h (quant_rows h (partition_lower h)
    (fun g q e hg hi => uniform h g q e hg (by omega)))⟩

/-- A numerical absolute bound, with the same constant for both formulas. -/
theorem max_absolute (h : Range n) :
    max |(a n : ℝ) - E n| |(a n : ℝ) - F n| ≤
      (H^4+H+700) * remainderScale n := by
  obtain ⟨lo,sh,e,f⟩ := inputs h
  exact max_le (absolute h.huge lo sh e) (absolute h.huge lo sh f)

theorem simultaneous (h : Range n) :
    relError E n < 1/(n:ℝ)^2 ∧ relError F n < 1/(n:ℝ)^2 := by
  obtain ⟨lo,sh,e,f⟩ := inputs h
  exact both h lo sh e f

end Explicit

/-- The concrete common threshold. No tests, input tables, or extra estimates are required. -/
theorem strict_bounds_explicit (n : ℕ) (hn : ⌈Real.exp ((10:ℝ)^32)⌉₊ ≤ n) :
    0 < a n ∧
      max (|(a n : ℝ) - E n| / (a n : ℝ)) (|(a n : ℝ) - F n| / (a n : ℝ)) <
        1 / (n:ℝ)^2 := by
  obtain ⟨he,hf⟩ := Explicit.simultaneous (Explicit.range_of_threshold hn)
  exact ⟨a_pos (Explicit.threshold_pos.trans_le hn),max_lt he hf⟩

end
end A002956
