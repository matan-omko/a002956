import A002956.ProfileRowLast
import A002956.ShapeDPCert34

namespace A002956.ProfileRow
open Transfer

theorem three_last (h : packedPoly 3 5 (ledgerBits 3 5) = defectTable 3 5) :
    Identity 3 := three_from (packed_entry checked_3_4) (packed_entry h)

end A002956.ProfileRow
