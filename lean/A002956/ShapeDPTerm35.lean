import A002956.ShapeOrbit35Data
import A002956.TransferReps35

namespace A002956.Transfer

theorem good_tree_3_5_15 :
    tree_3_5_15.check (Cache.guardBase (ProfileRow.ledgerFast 3 5)) = true := by
  rw [show ProfileRow.ledgerFast 3 5 = ProfileRow.ledgerBits 3 5 from
    funext fun x => ProfileRow.ledgerFast_eq_bits x]
  exact Orbit.check_ok rep35_ok orbits_tree_3_5_15

end A002956.Transfer
