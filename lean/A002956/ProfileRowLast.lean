import A002956.ProfileRowFast
import A002956.ProfileRowFour
import A002956.ProfileRowFive

namespace A002956.ProfileRow
open Transfer

theorem four : Identity 4 := four_from (packed_entry packed_4_3)

theorem five_last (h : packedPoly 5 3 (ledgerBits 5 3) = defectTable 5 3) :
    Identity 5 := five_from (packed_entry packed_5_2) (packed_entry h)

end A002956.ProfileRow
