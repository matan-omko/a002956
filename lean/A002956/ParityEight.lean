import A002956.ParityOrder
import A002956.ParityCoeffSix

namespace A002956.Power
open Deep

/-- Through order nine, the two tests require only the first five positive
moments of row one and the first four of row two. -/
theorem exactParity_through_nine {K : ℕ} (hk : K ≤ 9) : ExactParity K := by
  rw [exactParity_iff]
  constructor
  · by_cases he : (K+2)/2 = 5
    · rw [he,parity_coeff_1_5]; norm_num
    have hj : (K+2)/2 ≤ 4 := by omega
    rw [coeff_nine (by decide : 1∈rows) hj]
    generalize (K+2)/2 = j at *
    interval_cases j <;> decide +kernel
  · intro _
    by_cases he : K/2 = 4
    · rw [he,sharp_coeff_2]; norm_num
    have hj : K/2 ≤ 3 := by omega
    rw [coeff_nine (by decide : 2∈rows) hj]
    generalize K/2 = j at *
    interval_cases j <;> decide +kernel

theorem exactParity_eight : ExactParity 8 := exactParity_through_nine (by decide)

theorem exactParity_through_eleven {K : ℕ} (hk : K ≤ 11) : ExactParity K := by
  by_cases hl : K ≤ 9
  · exact exactParity_through_nine hl
  rw [exactParity_iff,show (K+2)/2=6 by omega,show K/2=5 by omega,
    parity_coeff_1_6,parity_coeff_2_5]
  norm_num

end A002956.Power
