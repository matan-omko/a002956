import A002956.CoefficientBits
import A002956.LargePairLedgerBits
import A002956.ProfileRowTable

namespace A002956.Transfer
open ProfileRow

set_option maxRecDepth 16384
set_option maxHeartbeats 30000000

theorem packed_two_0 : packedPoly 2 0 (ledgerBits 2 0) = defectTable 2 0 := by decide +kernel
theorem packed_two_1 : packedPoly 2 1 (ledgerBits 2 1) = defectTable 2 1 := by decide +kernel
theorem packed_two_2 : packedPoly 2 2 (ledgerBits 2 2) = defectTable 2 2 := by decide +kernel
theorem packed_two_3 : packedPoly 2 3 (ledgerBits 2 3) = defectTable 2 3 := by decide +kernel
theorem packed_two_4 : packedPoly 2 4 (ledgerBits 2 4) = defectTable 2 4 := by decide +kernel
theorem packed_two_5 : packedPoly 2 5 (ledgerBits 2 5) = defectTable 2 5 := by decide +kernel

theorem packed_two {b : ℕ} (hb : b≤5) :
    packedPoly 2 b (ledgerBits 2 b) = defectTable 2 b := by
  interval_cases b
  · exact packed_two_0
  · exact packed_two_1
  · exact packed_two_2
  · exact packed_two_3
  · exact packed_two_4
  · exact packed_two_5

end A002956.Transfer
