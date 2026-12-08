import A002956.ParityCoeffExtra
import A002956.SharpCoeff

namespace A002956.Deep
open Finset DeepProfile

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

/-- The first moment beyond the nine-row table has two extra defects.
The old row contributes 2925 and the two new defects add 1536 and 1431. -/
theorem parity_coeff_1_5 : coeff 1 5 = 5892 := by
  rw [coeff_short (by decide : 0 < 1) (by decide : 0 < 5)]
  change (∑ b ∈ range 10, DeepNewton.coeff (stencil 1 b) 5) / (1:ℚ) = _
  rw [sum_range_succ, sum_range_succ, defect_1_8.1, defect_1_9.1]
  rw [show 8 = maxDefect 1 + 1 by decide, verified_moment (g:=1) (by decide) 5]
  decide +kernel

theorem parity_coeff_2_5 : coeff 2 5 = 234 := by
  rw [recover_more (g:=2) (d:=5) (by decide) (by decide) (by decide)]
  decide +kernel

end A002956.Deep
