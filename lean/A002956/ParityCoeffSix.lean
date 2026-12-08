import A002956.ParityCoeff

namespace A002956.Deep
open Finset DeepProfile Transfer ProfileRow

set_option maxRecDepth 65536
set_option maxHeartbeats 100000000

/-- The univariate row at order six needs defects through eleven. -/
theorem parity_coeff_1_6 : coeff 1 6 = 57849 := by
  rw [coeff_short (by decide : 0 < 1) (by decide : 0 < 6)]
  change (∑ b ∈ range 12, DeepNewton.coeff (stencil 1 b) 6) / (1:ℚ) = _
  rw [sum_range_succ, sum_range_succ, sum_range_succ, sum_range_succ,
    defect_1_8.2.1, defect_1_9.2.1, defect_1_10.1, defect_1_11.1]
  rw [show 8 = maxDefect 1 + 1 by decide, verified_moment (g:=1) (by decide) 6]
  decide +kernel

end A002956.Deep
