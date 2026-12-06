import A002956.ProfileRowPacked

namespace A002956.ProfileRow
open Transfer
set_option maxHeartbeats 8000000
set_option maxRecDepth 18000

theorem packed_3_0 : packedPoly 3 0 (ledgerBits 3 0) = defectTable 3 0 := by
  decide +kernel

theorem packed_3_1 : packedPoly 3 1 (ledgerBits 3 1) = defectTable 3 1 := by
  decide +kernel

theorem packed_3_2 : packedPoly 3 2 (ledgerBits 3 2) = defectTable 3 2 := by
  decide +kernel

theorem packed_4_0 : packedPoly 4 0 (ledgerBits 4 0) = defectTable 4 0 := by
  decide +kernel

theorem packed_4_1 : packedPoly 4 1 (ledgerBits 4 1) = defectTable 4 1 := by
  decide +kernel

theorem packed_4_2 : packedPoly 4 2 (ledgerBits 4 2) = defectTable 4 2 := by
  decide +kernel

theorem packed_5_0 : packedPoly 5 0 (ledgerBits 5 0) = defectTable 5 0 := by
  decide +kernel

theorem packed_5_1 : packedPoly 5 1 (ledgerBits 5 1) = defectTable 5 1 := by
  decide +kernel

end A002956.ProfileRow
