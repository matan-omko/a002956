import A002956.PeakCertSmall
import A002956.PeakCertTwo6
import A002956.PeakCertTwo7

/-! Reuse the full-polynomial equalities for the early Newton moments. -/
namespace A002956.Deep
open DeepProfile Transfer ProfileRow

set_option maxRecDepth 65536
set_option maxHeartbeats 100000000

theorem packed_stencil (g b : ℕ) [NeZero g] :
    stencil g b = descending b (packedPoly g b (ledgerFast g b)) := by
  rw [stencil, fast_correct, show ledgerFast g b = ledgerBits g b from funext ledgerFast_eq_bits]

theorem defect_1_8 :
    DeepNewton.coeff (stencil 1 8) 5 = 1536 ∧
    DeepNewton.coeff (stencil 1 8) 6 = 12224 ∧
    DeepNewton.coeff (stencil 1 8) 7 = -36448 ∧
    DeepNewton.coeff (stencil 1 8) 8 = 1305232 := by
  simp only [moments8]
  decide +kernel

theorem defect_1_9 :
    DeepNewton.coeff (stencil 1 9) 5 = 1431 ∧
    DeepNewton.coeff (stencil 1 9) 6 = 10881 ∧
    DeepNewton.coeff (stencil 1 9) 7 = -25101 ∧
    DeepNewton.coeff (stencil 1 9) 8 = 1123020 := by
  simp only [moments9]
  decide +kernel

theorem defect_1_10 :
    DeepNewton.coeff (stencil 1 10) 6 = 17400 ∧
    DeepNewton.coeff (stencil 1 10) 7 = 79700 ∧
    DeepNewton.coeff (stencil 1 10) 8 = 82250 := by
  simp only [moments10]
  decide +kernel

theorem defect_1_11 :
    DeepNewton.coeff (stencil 1 11) 6 = 21901 ∧
    DeepNewton.coeff (stencil 1 11) 7 = -26785 ∧
    DeepNewton.coeff (stencil 1 11) 8 = 1759428 := by
  simp only [moments11]
  decide +kernel

theorem defect_1_12 :
    DeepNewton.coeff (stencil 1 12) 7 = 62208 ∧
    DeepNewton.coeff (stencil 1 12) 8 = 3792960 := by
  simp only [moments12]
  decide +kernel

theorem defect_1_13 :
    DeepNewton.coeff (stencil 1 13) 7 = 269893 ∧
    DeepNewton.coeff (stencil 1 13) 8 = -597402 := by
  simp only [moments13]
  decide +kernel

theorem defect_2_6 :
    DeepNewton.coeff (stencil 2 6) 6 = 1872 ∧
    DeepNewton.coeff (stencil 2 6) 7 = -2664 ∧
    DeepNewton.coeff (stencil 2 6) 8 = 78396 := by
  simp only [momentsTwo6]
  decide +kernel

theorem defect_2_7 :
    DeepNewton.coeff (stencil 2 7) 7 = 21854 ∧
    DeepNewton.coeff (stencil 2 7) 8 = -106568 := by
  simp only [momentsTwo7]
  decide +kernel

end A002956.Deep
