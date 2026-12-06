import A002956.TransferOrbit53Data
import A002956.TransferReps53

namespace A002956.Transfer

theorem good_tree_5_3_15 :
    tree_5_3_15.check (Cache.guardBase (ProfileRow.ledgerBits 5 3)) = true :=
  Orbit.check_ok rep53_ok orbits_tree_5_3_15

end A002956.Transfer
