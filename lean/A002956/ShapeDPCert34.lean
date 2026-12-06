import A002956.ShapeDP34
import A002956.LargePairLedgerBits
import A002956.ProfileRowTable
import A002956.CoefficientBits

namespace A002956.Transfer

set_option maxHeartbeats 20000000
set_option maxRecDepth 16384

theorem good_tree_3_4_12_l_l_l_l : tree_3_4_12_l_l_l_l.check (Cache.guardBase (ProfileRow.ledgerBits 3 4)) = true := by
  decide +kernel

theorem good_tree_3_4_12_l_l_l_r : tree_3_4_12_l_l_l_r.check (Cache.guardBase (ProfileRow.ledgerBits 3 4)) = true := by
  decide +kernel

theorem good_tree_3_4_12_l_l_l : tree_3_4_12_l_l_l.check (Cache.guardBase (ProfileRow.ledgerBits 3 4)) = true := by
  exact Cache.check_node (by decide +kernel) good_tree_3_4_12_l_l_l_l good_tree_3_4_12_l_l_l_r

theorem good_tree_3_4_12_l_l_r_l : tree_3_4_12_l_l_r_l.check (Cache.guardBase (ProfileRow.ledgerBits 3 4)) = true := by
  decide +kernel

theorem good_tree_3_4_12_l_l_r_r : tree_3_4_12_l_l_r_r.check (Cache.guardBase (ProfileRow.ledgerBits 3 4)) = true := by
  decide +kernel

theorem good_tree_3_4_12_l_l_r : tree_3_4_12_l_l_r.check (Cache.guardBase (ProfileRow.ledgerBits 3 4)) = true := by
  exact Cache.check_node (by decide +kernel) good_tree_3_4_12_l_l_r_l good_tree_3_4_12_l_l_r_r

theorem good_tree_3_4_12_l_l : tree_3_4_12_l_l.check (Cache.guardBase (ProfileRow.ledgerBits 3 4)) = true := by
  exact Cache.check_node (by decide +kernel) good_tree_3_4_12_l_l_l good_tree_3_4_12_l_l_r

theorem good_tree_3_4_12_l_r_l_l : tree_3_4_12_l_r_l_l.check (Cache.guardBase (ProfileRow.ledgerBits 3 4)) = true := by
  decide +kernel

theorem good_tree_3_4_12_l_r_l_r : tree_3_4_12_l_r_l_r.check (Cache.guardBase (ProfileRow.ledgerBits 3 4)) = true := by
  decide +kernel

theorem good_tree_3_4_12_l_r_l : tree_3_4_12_l_r_l.check (Cache.guardBase (ProfileRow.ledgerBits 3 4)) = true := by
  exact Cache.check_node (by decide +kernel) good_tree_3_4_12_l_r_l_l good_tree_3_4_12_l_r_l_r

theorem good_tree_3_4_12_l_r_r_l : tree_3_4_12_l_r_r_l.check (Cache.guardBase (ProfileRow.ledgerBits 3 4)) = true := by
  decide +kernel

theorem good_tree_3_4_12_l_r_r_r : tree_3_4_12_l_r_r_r.check (Cache.guardBase (ProfileRow.ledgerBits 3 4)) = true := by
  decide +kernel

theorem good_tree_3_4_12_l_r_r : tree_3_4_12_l_r_r.check (Cache.guardBase (ProfileRow.ledgerBits 3 4)) = true := by
  exact Cache.check_node (by decide +kernel) good_tree_3_4_12_l_r_r_l good_tree_3_4_12_l_r_r_r

theorem good_tree_3_4_12_l_r : tree_3_4_12_l_r.check (Cache.guardBase (ProfileRow.ledgerBits 3 4)) = true := by
  exact Cache.check_node (by decide +kernel) good_tree_3_4_12_l_r_l good_tree_3_4_12_l_r_r

theorem good_tree_3_4_12_l : tree_3_4_12_l.check (Cache.guardBase (ProfileRow.ledgerBits 3 4)) = true := by
  exact Cache.check_node (by decide +kernel) good_tree_3_4_12_l_l good_tree_3_4_12_l_r

theorem good_tree_3_4_12_r_l_l_l : tree_3_4_12_r_l_l_l.check (Cache.guardBase (ProfileRow.ledgerBits 3 4)) = true := by
  decide +kernel

theorem good_tree_3_4_12_r_l_l_r : tree_3_4_12_r_l_l_r.check (Cache.guardBase (ProfileRow.ledgerBits 3 4)) = true := by
  decide +kernel

theorem good_tree_3_4_12_r_l_l : tree_3_4_12_r_l_l.check (Cache.guardBase (ProfileRow.ledgerBits 3 4)) = true := by
  exact Cache.check_node (by decide +kernel) good_tree_3_4_12_r_l_l_l good_tree_3_4_12_r_l_l_r

theorem good_tree_3_4_12_r_l_r_l : tree_3_4_12_r_l_r_l.check (Cache.guardBase (ProfileRow.ledgerBits 3 4)) = true := by
  decide +kernel

theorem good_tree_3_4_12_r_l_r_r : tree_3_4_12_r_l_r_r.check (Cache.guardBase (ProfileRow.ledgerBits 3 4)) = true := by
  decide +kernel

theorem good_tree_3_4_12_r_l_r : tree_3_4_12_r_l_r.check (Cache.guardBase (ProfileRow.ledgerBits 3 4)) = true := by
  exact Cache.check_node (by decide +kernel) good_tree_3_4_12_r_l_r_l good_tree_3_4_12_r_l_r_r

theorem good_tree_3_4_12_r_l : tree_3_4_12_r_l.check (Cache.guardBase (ProfileRow.ledgerBits 3 4)) = true := by
  exact Cache.check_node (by decide +kernel) good_tree_3_4_12_r_l_l good_tree_3_4_12_r_l_r

theorem good_tree_3_4_12_r_r_l_l : tree_3_4_12_r_r_l_l.check (Cache.guardBase (ProfileRow.ledgerBits 3 4)) = true := by
  decide +kernel

theorem good_tree_3_4_12_r_r_l_r : tree_3_4_12_r_r_l_r.check (Cache.guardBase (ProfileRow.ledgerBits 3 4)) = true := by
  decide +kernel

theorem good_tree_3_4_12_r_r_l : tree_3_4_12_r_r_l.check (Cache.guardBase (ProfileRow.ledgerBits 3 4)) = true := by
  exact Cache.check_node (by decide +kernel) good_tree_3_4_12_r_r_l_l good_tree_3_4_12_r_r_l_r

theorem good_tree_3_4_12_r_r_r_l : tree_3_4_12_r_r_r_l.check (Cache.guardBase (ProfileRow.ledgerBits 3 4)) = true := by
  decide +kernel

theorem good_tree_3_4_12_r_r_r_r : tree_3_4_12_r_r_r_r.check (Cache.guardBase (ProfileRow.ledgerBits 3 4)) = true := by
  decide +kernel

theorem good_tree_3_4_12_r_r_r : tree_3_4_12_r_r_r.check (Cache.guardBase (ProfileRow.ledgerBits 3 4)) = true := by
  exact Cache.check_node (by decide +kernel) good_tree_3_4_12_r_r_r_l good_tree_3_4_12_r_r_r_r

theorem good_tree_3_4_12_r_r : tree_3_4_12_r_r.check (Cache.guardBase (ProfileRow.ledgerBits 3 4)) = true := by
  exact Cache.check_node (by decide +kernel) good_tree_3_4_12_r_r_l good_tree_3_4_12_r_r_r

theorem good_tree_3_4_12_r : tree_3_4_12_r.check (Cache.guardBase (ProfileRow.ledgerBits 3 4)) = true := by
  exact Cache.check_node (by decide +kernel) good_tree_3_4_12_r_l good_tree_3_4_12_r_r

theorem good_tree_3_4_12 : tree_3_4_12.check (Cache.guardBase (ProfileRow.ledgerBits 3 4)) = true := by
  exact Cache.check_node (by decide +kernel) good_tree_3_4_12_l good_tree_3_4_12_r

theorem good_tree_3_4_11_l_l_l_l : tree_3_4_11_l_l_l_l.check (Cache.guardStep 3 4 4 2 tree_3_4_12) = true := by
  decide +kernel

theorem good_tree_3_4_11_l_l_l_r : tree_3_4_11_l_l_l_r.check (Cache.guardStep 3 4 4 2 tree_3_4_12) = true := by
  decide +kernel

theorem good_tree_3_4_11_l_l_l : tree_3_4_11_l_l_l.check (Cache.guardStep 3 4 4 2 tree_3_4_12) = true := by
  exact Cache.check_node (by decide +kernel) good_tree_3_4_11_l_l_l_l good_tree_3_4_11_l_l_l_r

theorem good_tree_3_4_11_l_l_r_l : tree_3_4_11_l_l_r_l.check (Cache.guardStep 3 4 4 2 tree_3_4_12) = true := by
  decide +kernel

theorem good_tree_3_4_11_l_l_r_r : tree_3_4_11_l_l_r_r.check (Cache.guardStep 3 4 4 2 tree_3_4_12) = true := by
  decide +kernel

theorem good_tree_3_4_11_l_l_r : tree_3_4_11_l_l_r.check (Cache.guardStep 3 4 4 2 tree_3_4_12) = true := by
  exact Cache.check_node (by decide +kernel) good_tree_3_4_11_l_l_r_l good_tree_3_4_11_l_l_r_r

theorem good_tree_3_4_11_l_l : tree_3_4_11_l_l.check (Cache.guardStep 3 4 4 2 tree_3_4_12) = true := by
  exact Cache.check_node (by decide +kernel) good_tree_3_4_11_l_l_l good_tree_3_4_11_l_l_r

theorem good_tree_3_4_11_l_r_l_l : tree_3_4_11_l_r_l_l.check (Cache.guardStep 3 4 4 2 tree_3_4_12) = true := by
  decide +kernel

theorem good_tree_3_4_11_l_r_l_r : tree_3_4_11_l_r_l_r.check (Cache.guardStep 3 4 4 2 tree_3_4_12) = true := by
  decide +kernel

theorem good_tree_3_4_11_l_r_l : tree_3_4_11_l_r_l.check (Cache.guardStep 3 4 4 2 tree_3_4_12) = true := by
  exact Cache.check_node (by decide +kernel) good_tree_3_4_11_l_r_l_l good_tree_3_4_11_l_r_l_r

theorem good_tree_3_4_11_l_r_r_l : tree_3_4_11_l_r_r_l.check (Cache.guardStep 3 4 4 2 tree_3_4_12) = true := by
  decide +kernel

theorem good_tree_3_4_11_l_r_r_r : tree_3_4_11_l_r_r_r.check (Cache.guardStep 3 4 4 2 tree_3_4_12) = true := by
  decide +kernel

theorem good_tree_3_4_11_l_r_r : tree_3_4_11_l_r_r.check (Cache.guardStep 3 4 4 2 tree_3_4_12) = true := by
  exact Cache.check_node (by decide +kernel) good_tree_3_4_11_l_r_r_l good_tree_3_4_11_l_r_r_r

theorem good_tree_3_4_11_l_r : tree_3_4_11_l_r.check (Cache.guardStep 3 4 4 2 tree_3_4_12) = true := by
  exact Cache.check_node (by decide +kernel) good_tree_3_4_11_l_r_l good_tree_3_4_11_l_r_r

theorem good_tree_3_4_11_l : tree_3_4_11_l.check (Cache.guardStep 3 4 4 2 tree_3_4_12) = true := by
  exact Cache.check_node (by decide +kernel) good_tree_3_4_11_l_l good_tree_3_4_11_l_r

theorem good_tree_3_4_11_r_l_l_l : tree_3_4_11_r_l_l_l.check (Cache.guardStep 3 4 4 2 tree_3_4_12) = true := by
  decide +kernel

theorem good_tree_3_4_11_r_l_l_r : tree_3_4_11_r_l_l_r.check (Cache.guardStep 3 4 4 2 tree_3_4_12) = true := by
  decide +kernel

theorem good_tree_3_4_11_r_l_l : tree_3_4_11_r_l_l.check (Cache.guardStep 3 4 4 2 tree_3_4_12) = true := by
  exact Cache.check_node (by decide +kernel) good_tree_3_4_11_r_l_l_l good_tree_3_4_11_r_l_l_r

theorem good_tree_3_4_11_r_l_r_l : tree_3_4_11_r_l_r_l.check (Cache.guardStep 3 4 4 2 tree_3_4_12) = true := by
  decide +kernel

theorem good_tree_3_4_11_r_l_r_r : tree_3_4_11_r_l_r_r.check (Cache.guardStep 3 4 4 2 tree_3_4_12) = true := by
  decide +kernel

theorem good_tree_3_4_11_r_l_r : tree_3_4_11_r_l_r.check (Cache.guardStep 3 4 4 2 tree_3_4_12) = true := by
  exact Cache.check_node (by decide +kernel) good_tree_3_4_11_r_l_r_l good_tree_3_4_11_r_l_r_r

theorem good_tree_3_4_11_r_l : tree_3_4_11_r_l.check (Cache.guardStep 3 4 4 2 tree_3_4_12) = true := by
  exact Cache.check_node (by decide +kernel) good_tree_3_4_11_r_l_l good_tree_3_4_11_r_l_r

theorem good_tree_3_4_11_r_r_l_l : tree_3_4_11_r_r_l_l.check (Cache.guardStep 3 4 4 2 tree_3_4_12) = true := by
  decide +kernel

theorem good_tree_3_4_11_r_r_l_r : tree_3_4_11_r_r_l_r.check (Cache.guardStep 3 4 4 2 tree_3_4_12) = true := by
  decide +kernel

theorem good_tree_3_4_11_r_r_l : tree_3_4_11_r_r_l.check (Cache.guardStep 3 4 4 2 tree_3_4_12) = true := by
  exact Cache.check_node (by decide +kernel) good_tree_3_4_11_r_r_l_l good_tree_3_4_11_r_r_l_r

theorem good_tree_3_4_11_r_r_r_l : tree_3_4_11_r_r_r_l.check (Cache.guardStep 3 4 4 2 tree_3_4_12) = true := by
  decide +kernel

theorem good_tree_3_4_11_r_r_r_r : tree_3_4_11_r_r_r_r.check (Cache.guardStep 3 4 4 2 tree_3_4_12) = true := by
  decide +kernel

theorem good_tree_3_4_11_r_r_r : tree_3_4_11_r_r_r.check (Cache.guardStep 3 4 4 2 tree_3_4_12) = true := by
  exact Cache.check_node (by decide +kernel) good_tree_3_4_11_r_r_r_l good_tree_3_4_11_r_r_r_r

theorem good_tree_3_4_11_r_r : tree_3_4_11_r_r.check (Cache.guardStep 3 4 4 2 tree_3_4_12) = true := by
  exact Cache.check_node (by decide +kernel) good_tree_3_4_11_r_r_l good_tree_3_4_11_r_r_r

theorem good_tree_3_4_11_r : tree_3_4_11_r.check (Cache.guardStep 3 4 4 2 tree_3_4_12) = true := by
  exact Cache.check_node (by decide +kernel) good_tree_3_4_11_r_l good_tree_3_4_11_r_r

theorem good_tree_3_4_11 : tree_3_4_11.check (Cache.guardStep 3 4 4 2 tree_3_4_12) = true := by
  exact Cache.check_node (by decide +kernel) good_tree_3_4_11_l good_tree_3_4_11_r

theorem good_tree_3_4_10_l_l_l_l : tree_3_4_10_l_l_l_l.check (Cache.guardStep 3 4 4 1 tree_3_4_11) = true := by
  decide +kernel

theorem good_tree_3_4_10_l_l_l_r : tree_3_4_10_l_l_l_r.check (Cache.guardStep 3 4 4 1 tree_3_4_11) = true := by
  decide +kernel

theorem good_tree_3_4_10_l_l_l : tree_3_4_10_l_l_l.check (Cache.guardStep 3 4 4 1 tree_3_4_11) = true := by
  exact Cache.check_node (by decide +kernel) good_tree_3_4_10_l_l_l_l good_tree_3_4_10_l_l_l_r

theorem good_tree_3_4_10_l_l_r_l : tree_3_4_10_l_l_r_l.check (Cache.guardStep 3 4 4 1 tree_3_4_11) = true := by
  decide +kernel

theorem good_tree_3_4_10_l_l_r_r : tree_3_4_10_l_l_r_r.check (Cache.guardStep 3 4 4 1 tree_3_4_11) = true := by
  decide +kernel

theorem good_tree_3_4_10_l_l_r : tree_3_4_10_l_l_r.check (Cache.guardStep 3 4 4 1 tree_3_4_11) = true := by
  exact Cache.check_node (by decide +kernel) good_tree_3_4_10_l_l_r_l good_tree_3_4_10_l_l_r_r

theorem good_tree_3_4_10_l_l : tree_3_4_10_l_l.check (Cache.guardStep 3 4 4 1 tree_3_4_11) = true := by
  exact Cache.check_node (by decide +kernel) good_tree_3_4_10_l_l_l good_tree_3_4_10_l_l_r

theorem good_tree_3_4_10_l_r_l_l : tree_3_4_10_l_r_l_l.check (Cache.guardStep 3 4 4 1 tree_3_4_11) = true := by
  decide +kernel

theorem good_tree_3_4_10_l_r_l_r : tree_3_4_10_l_r_l_r.check (Cache.guardStep 3 4 4 1 tree_3_4_11) = true := by
  decide +kernel

theorem good_tree_3_4_10_l_r_l : tree_3_4_10_l_r_l.check (Cache.guardStep 3 4 4 1 tree_3_4_11) = true := by
  exact Cache.check_node (by decide +kernel) good_tree_3_4_10_l_r_l_l good_tree_3_4_10_l_r_l_r

theorem good_tree_3_4_10_l_r_r_l : tree_3_4_10_l_r_r_l.check (Cache.guardStep 3 4 4 1 tree_3_4_11) = true := by
  decide +kernel

theorem good_tree_3_4_10_l_r_r_r : tree_3_4_10_l_r_r_r.check (Cache.guardStep 3 4 4 1 tree_3_4_11) = true := by
  decide +kernel

theorem good_tree_3_4_10_l_r_r : tree_3_4_10_l_r_r.check (Cache.guardStep 3 4 4 1 tree_3_4_11) = true := by
  exact Cache.check_node (by decide +kernel) good_tree_3_4_10_l_r_r_l good_tree_3_4_10_l_r_r_r

theorem good_tree_3_4_10_l_r : tree_3_4_10_l_r.check (Cache.guardStep 3 4 4 1 tree_3_4_11) = true := by
  exact Cache.check_node (by decide +kernel) good_tree_3_4_10_l_r_l good_tree_3_4_10_l_r_r

theorem good_tree_3_4_10_l : tree_3_4_10_l.check (Cache.guardStep 3 4 4 1 tree_3_4_11) = true := by
  exact Cache.check_node (by decide +kernel) good_tree_3_4_10_l_l good_tree_3_4_10_l_r

theorem good_tree_3_4_10_r_l_l_l : tree_3_4_10_r_l_l_l.check (Cache.guardStep 3 4 4 1 tree_3_4_11) = true := by
  decide +kernel

theorem good_tree_3_4_10_r_l_l_r : tree_3_4_10_r_l_l_r.check (Cache.guardStep 3 4 4 1 tree_3_4_11) = true := by
  decide +kernel

theorem good_tree_3_4_10_r_l_l : tree_3_4_10_r_l_l.check (Cache.guardStep 3 4 4 1 tree_3_4_11) = true := by
  exact Cache.check_node (by decide +kernel) good_tree_3_4_10_r_l_l_l good_tree_3_4_10_r_l_l_r

theorem good_tree_3_4_10_r_l_r_l : tree_3_4_10_r_l_r_l.check (Cache.guardStep 3 4 4 1 tree_3_4_11) = true := by
  decide +kernel

theorem good_tree_3_4_10_r_l_r_r : tree_3_4_10_r_l_r_r.check (Cache.guardStep 3 4 4 1 tree_3_4_11) = true := by
  decide +kernel

theorem good_tree_3_4_10_r_l_r : tree_3_4_10_r_l_r.check (Cache.guardStep 3 4 4 1 tree_3_4_11) = true := by
  exact Cache.check_node (by decide +kernel) good_tree_3_4_10_r_l_r_l good_tree_3_4_10_r_l_r_r

theorem good_tree_3_4_10_r_l : tree_3_4_10_r_l.check (Cache.guardStep 3 4 4 1 tree_3_4_11) = true := by
  exact Cache.check_node (by decide +kernel) good_tree_3_4_10_r_l_l good_tree_3_4_10_r_l_r

theorem good_tree_3_4_10_r_r_l_l : tree_3_4_10_r_r_l_l.check (Cache.guardStep 3 4 4 1 tree_3_4_11) = true := by
  decide +kernel

theorem good_tree_3_4_10_r_r_l_r : tree_3_4_10_r_r_l_r.check (Cache.guardStep 3 4 4 1 tree_3_4_11) = true := by
  decide +kernel

theorem good_tree_3_4_10_r_r_l : tree_3_4_10_r_r_l.check (Cache.guardStep 3 4 4 1 tree_3_4_11) = true := by
  exact Cache.check_node (by decide +kernel) good_tree_3_4_10_r_r_l_l good_tree_3_4_10_r_r_l_r

theorem good_tree_3_4_10_r_r_r_l : tree_3_4_10_r_r_r_l.check (Cache.guardStep 3 4 4 1 tree_3_4_11) = true := by
  decide +kernel

theorem good_tree_3_4_10_r_r_r_r : tree_3_4_10_r_r_r_r.check (Cache.guardStep 3 4 4 1 tree_3_4_11) = true := by
  decide +kernel

theorem good_tree_3_4_10_r_r_r : tree_3_4_10_r_r_r.check (Cache.guardStep 3 4 4 1 tree_3_4_11) = true := by
  exact Cache.check_node (by decide +kernel) good_tree_3_4_10_r_r_r_l good_tree_3_4_10_r_r_r_r

theorem good_tree_3_4_10_r_r : tree_3_4_10_r_r.check (Cache.guardStep 3 4 4 1 tree_3_4_11) = true := by
  exact Cache.check_node (by decide +kernel) good_tree_3_4_10_r_r_l good_tree_3_4_10_r_r_r

theorem good_tree_3_4_10_r : tree_3_4_10_r.check (Cache.guardStep 3 4 4 1 tree_3_4_11) = true := by
  exact Cache.check_node (by decide +kernel) good_tree_3_4_10_r_l good_tree_3_4_10_r_r

theorem good_tree_3_4_10 : tree_3_4_10.check (Cache.guardStep 3 4 4 1 tree_3_4_11) = true := by
  exact Cache.check_node (by decide +kernel) good_tree_3_4_10_l good_tree_3_4_10_r

theorem good_tree_3_4_9_l_l_l : tree_3_4_9_l_l_l.check (Cache.guardStep 3 4 4 0 tree_3_4_10) = true := by
  decide +kernel

theorem good_tree_3_4_9_l_l_r : tree_3_4_9_l_l_r.check (Cache.guardStep 3 4 4 0 tree_3_4_10) = true := by
  decide +kernel

theorem good_tree_3_4_9_l_l : tree_3_4_9_l_l.check (Cache.guardStep 3 4 4 0 tree_3_4_10) = true := by
  exact Cache.check_node (by decide +kernel) good_tree_3_4_9_l_l_l good_tree_3_4_9_l_l_r

theorem good_tree_3_4_9_l_r_l : tree_3_4_9_l_r_l.check (Cache.guardStep 3 4 4 0 tree_3_4_10) = true := by
  decide +kernel

theorem good_tree_3_4_9_l_r_r : tree_3_4_9_l_r_r.check (Cache.guardStep 3 4 4 0 tree_3_4_10) = true := by
  decide +kernel

theorem good_tree_3_4_9_l_r : tree_3_4_9_l_r.check (Cache.guardStep 3 4 4 0 tree_3_4_10) = true := by
  exact Cache.check_node (by decide +kernel) good_tree_3_4_9_l_r_l good_tree_3_4_9_l_r_r

theorem good_tree_3_4_9_l : tree_3_4_9_l.check (Cache.guardStep 3 4 4 0 tree_3_4_10) = true := by
  exact Cache.check_node (by decide +kernel) good_tree_3_4_9_l_l good_tree_3_4_9_l_r

theorem good_tree_3_4_9_r_l_l : tree_3_4_9_r_l_l.check (Cache.guardStep 3 4 4 0 tree_3_4_10) = true := by
  decide +kernel

theorem good_tree_3_4_9_r_l_r : tree_3_4_9_r_l_r.check (Cache.guardStep 3 4 4 0 tree_3_4_10) = true := by
  decide +kernel

theorem good_tree_3_4_9_r_l : tree_3_4_9_r_l.check (Cache.guardStep 3 4 4 0 tree_3_4_10) = true := by
  exact Cache.check_node (by decide +kernel) good_tree_3_4_9_r_l_l good_tree_3_4_9_r_l_r

theorem good_tree_3_4_9_r_r_l : tree_3_4_9_r_r_l.check (Cache.guardStep 3 4 4 0 tree_3_4_10) = true := by
  decide +kernel

theorem good_tree_3_4_9_r_r_r : tree_3_4_9_r_r_r.check (Cache.guardStep 3 4 4 0 tree_3_4_10) = true := by
  decide +kernel

theorem good_tree_3_4_9_r_r : tree_3_4_9_r_r.check (Cache.guardStep 3 4 4 0 tree_3_4_10) = true := by
  exact Cache.check_node (by decide +kernel) good_tree_3_4_9_r_r_l good_tree_3_4_9_r_r_r

theorem good_tree_3_4_9_r : tree_3_4_9_r.check (Cache.guardStep 3 4 4 0 tree_3_4_10) = true := by
  exact Cache.check_node (by decide +kernel) good_tree_3_4_9_r_l good_tree_3_4_9_r_r

theorem good_tree_3_4_9 : tree_3_4_9.check (Cache.guardStep 3 4 4 0 tree_3_4_10) = true := by
  exact Cache.check_node (by decide +kernel) good_tree_3_4_9_l good_tree_3_4_9_r

theorem good_tree_3_4_8_l_l_l : tree_3_4_8_l_l_l.check (Cache.guardStep 3 4 3 2 tree_3_4_9) = true := by
  decide +kernel

theorem good_tree_3_4_8_l_l_r : tree_3_4_8_l_l_r.check (Cache.guardStep 3 4 3 2 tree_3_4_9) = true := by
  decide +kernel

theorem good_tree_3_4_8_l_l : tree_3_4_8_l_l.check (Cache.guardStep 3 4 3 2 tree_3_4_9) = true := by
  exact Cache.check_node (by decide +kernel) good_tree_3_4_8_l_l_l good_tree_3_4_8_l_l_r

theorem good_tree_3_4_8_l_r_l : tree_3_4_8_l_r_l.check (Cache.guardStep 3 4 3 2 tree_3_4_9) = true := by
  decide +kernel

theorem good_tree_3_4_8_l_r_r : tree_3_4_8_l_r_r.check (Cache.guardStep 3 4 3 2 tree_3_4_9) = true := by
  decide +kernel

theorem good_tree_3_4_8_l_r : tree_3_4_8_l_r.check (Cache.guardStep 3 4 3 2 tree_3_4_9) = true := by
  exact Cache.check_node (by decide +kernel) good_tree_3_4_8_l_r_l good_tree_3_4_8_l_r_r

theorem good_tree_3_4_8_l : tree_3_4_8_l.check (Cache.guardStep 3 4 3 2 tree_3_4_9) = true := by
  exact Cache.check_node (by decide +kernel) good_tree_3_4_8_l_l good_tree_3_4_8_l_r

theorem good_tree_3_4_8_r_l_l : tree_3_4_8_r_l_l.check (Cache.guardStep 3 4 3 2 tree_3_4_9) = true := by
  decide +kernel

theorem good_tree_3_4_8_r_l_r : tree_3_4_8_r_l_r.check (Cache.guardStep 3 4 3 2 tree_3_4_9) = true := by
  decide +kernel

theorem good_tree_3_4_8_r_l : tree_3_4_8_r_l.check (Cache.guardStep 3 4 3 2 tree_3_4_9) = true := by
  exact Cache.check_node (by decide +kernel) good_tree_3_4_8_r_l_l good_tree_3_4_8_r_l_r

theorem good_tree_3_4_8_r_r_l : tree_3_4_8_r_r_l.check (Cache.guardStep 3 4 3 2 tree_3_4_9) = true := by
  decide +kernel

theorem good_tree_3_4_8_r_r_r : tree_3_4_8_r_r_r.check (Cache.guardStep 3 4 3 2 tree_3_4_9) = true := by
  decide +kernel

theorem good_tree_3_4_8_r_r : tree_3_4_8_r_r.check (Cache.guardStep 3 4 3 2 tree_3_4_9) = true := by
  exact Cache.check_node (by decide +kernel) good_tree_3_4_8_r_r_l good_tree_3_4_8_r_r_r

theorem good_tree_3_4_8_r : tree_3_4_8_r.check (Cache.guardStep 3 4 3 2 tree_3_4_9) = true := by
  exact Cache.check_node (by decide +kernel) good_tree_3_4_8_r_l good_tree_3_4_8_r_r

theorem good_tree_3_4_8 : tree_3_4_8.check (Cache.guardStep 3 4 3 2 tree_3_4_9) = true := by
  exact Cache.check_node (by decide +kernel) good_tree_3_4_8_l good_tree_3_4_8_r

theorem good_tree_3_4_7_l_l : tree_3_4_7_l_l.check (Cache.guardStep 3 4 3 1 tree_3_4_8) = true := by
  decide +kernel

theorem good_tree_3_4_7_l_r : tree_3_4_7_l_r.check (Cache.guardStep 3 4 3 1 tree_3_4_8) = true := by
  decide +kernel

theorem good_tree_3_4_7_l : tree_3_4_7_l.check (Cache.guardStep 3 4 3 1 tree_3_4_8) = true := by
  exact Cache.check_node (by decide +kernel) good_tree_3_4_7_l_l good_tree_3_4_7_l_r

theorem good_tree_3_4_7_r_l : tree_3_4_7_r_l.check (Cache.guardStep 3 4 3 1 tree_3_4_8) = true := by
  decide +kernel

theorem good_tree_3_4_7_r_r : tree_3_4_7_r_r.check (Cache.guardStep 3 4 3 1 tree_3_4_8) = true := by
  decide +kernel

theorem good_tree_3_4_7_r : tree_3_4_7_r.check (Cache.guardStep 3 4 3 1 tree_3_4_8) = true := by
  exact Cache.check_node (by decide +kernel) good_tree_3_4_7_r_l good_tree_3_4_7_r_r

theorem good_tree_3_4_7 : tree_3_4_7.check (Cache.guardStep 3 4 3 1 tree_3_4_8) = true := by
  exact Cache.check_node (by decide +kernel) good_tree_3_4_7_l good_tree_3_4_7_r

theorem good_tree_3_4_6_l_l : tree_3_4_6_l_l.check (Cache.guardStep 3 4 3 0 tree_3_4_7) = true := by
  decide +kernel

theorem good_tree_3_4_6_l_r : tree_3_4_6_l_r.check (Cache.guardStep 3 4 3 0 tree_3_4_7) = true := by
  decide +kernel

theorem good_tree_3_4_6_l : tree_3_4_6_l.check (Cache.guardStep 3 4 3 0 tree_3_4_7) = true := by
  exact Cache.check_node (by decide +kernel) good_tree_3_4_6_l_l good_tree_3_4_6_l_r

theorem good_tree_3_4_6_r_l : tree_3_4_6_r_l.check (Cache.guardStep 3 4 3 0 tree_3_4_7) = true := by
  decide +kernel

theorem good_tree_3_4_6_r_r : tree_3_4_6_r_r.check (Cache.guardStep 3 4 3 0 tree_3_4_7) = true := by
  decide +kernel

theorem good_tree_3_4_6_r : tree_3_4_6_r.check (Cache.guardStep 3 4 3 0 tree_3_4_7) = true := by
  exact Cache.check_node (by decide +kernel) good_tree_3_4_6_r_l good_tree_3_4_6_r_r

theorem good_tree_3_4_6 : tree_3_4_6.check (Cache.guardStep 3 4 3 0 tree_3_4_7) = true := by
  exact Cache.check_node (by decide +kernel) good_tree_3_4_6_l good_tree_3_4_6_r

theorem good_tree_3_4_5_l : tree_3_4_5_l.check (Cache.guardStep 3 4 2 2 tree_3_4_6) = true := by
  decide +kernel

theorem good_tree_3_4_5_r : tree_3_4_5_r.check (Cache.guardStep 3 4 2 2 tree_3_4_6) = true := by
  decide +kernel

theorem good_tree_3_4_5 : tree_3_4_5.check (Cache.guardStep 3 4 2 2 tree_3_4_6) = true := by
  exact Cache.check_node (by decide +kernel) good_tree_3_4_5_l good_tree_3_4_5_r

theorem good_tree_3_4_4_l : tree_3_4_4_l.check (Cache.guardStep 3 4 2 1 tree_3_4_5) = true := by
  decide +kernel

theorem good_tree_3_4_4_r : tree_3_4_4_r.check (Cache.guardStep 3 4 2 1 tree_3_4_5) = true := by
  decide +kernel

theorem good_tree_3_4_4 : tree_3_4_4.check (Cache.guardStep 3 4 2 1 tree_3_4_5) = true := by
  exact Cache.check_node (by decide +kernel) good_tree_3_4_4_l good_tree_3_4_4_r

theorem good_tree_3_4_3 : tree_3_4_3.check (Cache.guardStep 3 4 2 0 tree_3_4_4) = true := by
  decide +kernel

theorem good_tree_3_4_2 : tree_3_4_2.check (Cache.guardStep 3 4 1 2 tree_3_4_3) = true := by
  decide +kernel

theorem good_tree_3_4_1 : tree_3_4_1.check (Cache.guardStep 3 4 1 1 tree_3_4_2) = true := by
  decide +kernel

theorem good_tree_3_4_0 : tree_3_4_0.check (Cache.guardStep 3 4 1 0 tree_3_4_1) = true := by
  decide +kernel

theorem checked_3_4 :
    packedPoly 3 4 (ProfileRow.ledgerBits 3 4) = ProfileRow.defectTable 3 4 := by
  have h12 := Cache.base_ok 3 4 (ProfileRow.ledgerBits 3 4) good_tree_3_4_12
  have h11 := Cache.step_ok (g:=3) (b:=4) (i:=(⟨3,by decide⟩,⟨2,by decide⟩)) h12 good_tree_3_4_11
  have h10 := Cache.step_ok (g:=3) (b:=4) (i:=(⟨3,by decide⟩,⟨1,by decide⟩)) h11 good_tree_3_4_10
  have h9 := Cache.step_ok (g:=3) (b:=4) (i:=(⟨3,by decide⟩,⟨0,by decide⟩)) h10 good_tree_3_4_9
  have h8 := Cache.step_ok (g:=3) (b:=4) (i:=(⟨2,by decide⟩,⟨2,by decide⟩)) h9 good_tree_3_4_8
  have h7 := Cache.step_ok (g:=3) (b:=4) (i:=(⟨2,by decide⟩,⟨1,by decide⟩)) h8 good_tree_3_4_7
  have h6 := Cache.step_ok (g:=3) (b:=4) (i:=(⟨2,by decide⟩,⟨0,by decide⟩)) h7 good_tree_3_4_6
  have h5 := Cache.step_ok (g:=3) (b:=4) (i:=(⟨1,by decide⟩,⟨2,by decide⟩)) h6 good_tree_3_4_5
  have h4 := Cache.step_ok (g:=3) (b:=4) (i:=(⟨1,by decide⟩,⟨1,by decide⟩)) h5 good_tree_3_4_4
  have h3 := Cache.step_ok (g:=3) (b:=4) (i:=(⟨1,by decide⟩,⟨0,by decide⟩)) h4 good_tree_3_4_3
  have h2 := Cache.step_ok (g:=3) (b:=4) (i:=(⟨0,by decide⟩,⟨2,by decide⟩)) h3 good_tree_3_4_2
  have h1 := Cache.step_ok (g:=3) (b:=4) (i:=(⟨0,by decide⟩,⟨1,by decide⟩)) h2 good_tree_3_4_1
  have h0 := Cache.step_ok (g:=3) (b:=4) (i:=(⟨0,by decide⟩,⟨0,by decide⟩)) h1 good_tree_3_4_0
  exact h0 1 (ProfileRow.defectTable 3 4) (by decide +kernel)

end A002956.Transfer
