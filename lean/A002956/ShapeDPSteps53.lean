import A002956.ShapeDP53
import A002956.LargePairLedgerBits
import A002956.ProfileRowTable
import A002956.CoefficientBits

namespace A002956.Transfer

set_option maxHeartbeats 20000000
set_option maxRecDepth 16384

theorem good_tree_5_3_14_l_l_l_l_l_l : tree_5_3_14_l_l_l_l_l_l.check (Cache.guardStep 5 3 3 4 tree_5_3_15) = true := by
  decide +kernel

theorem good_tree_5_3_14_l_l_l_l_l_r : tree_5_3_14_l_l_l_l_l_r.check (Cache.guardStep 5 3 3 4 tree_5_3_15) = true := by
  decide +kernel

theorem good_tree_5_3_14_l_l_l_l_l : tree_5_3_14_l_l_l_l_l.check (Cache.guardStep 5 3 3 4 tree_5_3_15) = true := by
  exact Cache.check_node (by decide +kernel) good_tree_5_3_14_l_l_l_l_l_l good_tree_5_3_14_l_l_l_l_l_r

theorem good_tree_5_3_14_l_l_l_l_r_l : tree_5_3_14_l_l_l_l_r_l.check (Cache.guardStep 5 3 3 4 tree_5_3_15) = true := by
  decide +kernel

theorem good_tree_5_3_14_l_l_l_l_r_r : tree_5_3_14_l_l_l_l_r_r.check (Cache.guardStep 5 3 3 4 tree_5_3_15) = true := by
  decide +kernel

theorem good_tree_5_3_14_l_l_l_l_r : tree_5_3_14_l_l_l_l_r.check (Cache.guardStep 5 3 3 4 tree_5_3_15) = true := by
  exact Cache.check_node (by decide +kernel) good_tree_5_3_14_l_l_l_l_r_l good_tree_5_3_14_l_l_l_l_r_r

theorem good_tree_5_3_14_l_l_l_l : tree_5_3_14_l_l_l_l.check (Cache.guardStep 5 3 3 4 tree_5_3_15) = true := by
  exact Cache.check_node (by decide +kernel) good_tree_5_3_14_l_l_l_l_l good_tree_5_3_14_l_l_l_l_r

theorem good_tree_5_3_14_l_l_l_r_l_l : tree_5_3_14_l_l_l_r_l_l.check (Cache.guardStep 5 3 3 4 tree_5_3_15) = true := by
  decide +kernel

theorem good_tree_5_3_14_l_l_l_r_l_r : tree_5_3_14_l_l_l_r_l_r.check (Cache.guardStep 5 3 3 4 tree_5_3_15) = true := by
  decide +kernel

theorem good_tree_5_3_14_l_l_l_r_l : tree_5_3_14_l_l_l_r_l.check (Cache.guardStep 5 3 3 4 tree_5_3_15) = true := by
  exact Cache.check_node (by decide +kernel) good_tree_5_3_14_l_l_l_r_l_l good_tree_5_3_14_l_l_l_r_l_r

theorem good_tree_5_3_14_l_l_l_r_r_l : tree_5_3_14_l_l_l_r_r_l.check (Cache.guardStep 5 3 3 4 tree_5_3_15) = true := by
  decide +kernel

theorem good_tree_5_3_14_l_l_l_r_r_r : tree_5_3_14_l_l_l_r_r_r.check (Cache.guardStep 5 3 3 4 tree_5_3_15) = true := by
  decide +kernel

theorem good_tree_5_3_14_l_l_l_r_r : tree_5_3_14_l_l_l_r_r.check (Cache.guardStep 5 3 3 4 tree_5_3_15) = true := by
  exact Cache.check_node (by decide +kernel) good_tree_5_3_14_l_l_l_r_r_l good_tree_5_3_14_l_l_l_r_r_r

theorem good_tree_5_3_14_l_l_l_r : tree_5_3_14_l_l_l_r.check (Cache.guardStep 5 3 3 4 tree_5_3_15) = true := by
  exact Cache.check_node (by decide +kernel) good_tree_5_3_14_l_l_l_r_l good_tree_5_3_14_l_l_l_r_r

theorem good_tree_5_3_14_l_l_l : tree_5_3_14_l_l_l.check (Cache.guardStep 5 3 3 4 tree_5_3_15) = true := by
  exact Cache.check_node (by decide +kernel) good_tree_5_3_14_l_l_l_l good_tree_5_3_14_l_l_l_r

theorem good_tree_5_3_14_l_l_r_l_l_l : tree_5_3_14_l_l_r_l_l_l.check (Cache.guardStep 5 3 3 4 tree_5_3_15) = true := by
  decide +kernel

theorem good_tree_5_3_14_l_l_r_l_l_r : tree_5_3_14_l_l_r_l_l_r.check (Cache.guardStep 5 3 3 4 tree_5_3_15) = true := by
  decide +kernel

theorem good_tree_5_3_14_l_l_r_l_l : tree_5_3_14_l_l_r_l_l.check (Cache.guardStep 5 3 3 4 tree_5_3_15) = true := by
  exact Cache.check_node (by decide +kernel) good_tree_5_3_14_l_l_r_l_l_l good_tree_5_3_14_l_l_r_l_l_r

theorem good_tree_5_3_14_l_l_r_l_r_l : tree_5_3_14_l_l_r_l_r_l.check (Cache.guardStep 5 3 3 4 tree_5_3_15) = true := by
  decide +kernel

theorem good_tree_5_3_14_l_l_r_l_r_r : tree_5_3_14_l_l_r_l_r_r.check (Cache.guardStep 5 3 3 4 tree_5_3_15) = true := by
  decide +kernel

theorem good_tree_5_3_14_l_l_r_l_r : tree_5_3_14_l_l_r_l_r.check (Cache.guardStep 5 3 3 4 tree_5_3_15) = true := by
  exact Cache.check_node (by decide +kernel) good_tree_5_3_14_l_l_r_l_r_l good_tree_5_3_14_l_l_r_l_r_r

theorem good_tree_5_3_14_l_l_r_l : tree_5_3_14_l_l_r_l.check (Cache.guardStep 5 3 3 4 tree_5_3_15) = true := by
  exact Cache.check_node (by decide +kernel) good_tree_5_3_14_l_l_r_l_l good_tree_5_3_14_l_l_r_l_r

theorem good_tree_5_3_14_l_l_r_r_l_l : tree_5_3_14_l_l_r_r_l_l.check (Cache.guardStep 5 3 3 4 tree_5_3_15) = true := by
  decide +kernel

theorem good_tree_5_3_14_l_l_r_r_l_r : tree_5_3_14_l_l_r_r_l_r.check (Cache.guardStep 5 3 3 4 tree_5_3_15) = true := by
  decide +kernel

theorem good_tree_5_3_14_l_l_r_r_l : tree_5_3_14_l_l_r_r_l.check (Cache.guardStep 5 3 3 4 tree_5_3_15) = true := by
  exact Cache.check_node (by decide +kernel) good_tree_5_3_14_l_l_r_r_l_l good_tree_5_3_14_l_l_r_r_l_r

theorem good_tree_5_3_14_l_l_r_r_r_l : tree_5_3_14_l_l_r_r_r_l.check (Cache.guardStep 5 3 3 4 tree_5_3_15) = true := by
  decide +kernel

theorem good_tree_5_3_14_l_l_r_r_r_r : tree_5_3_14_l_l_r_r_r_r.check (Cache.guardStep 5 3 3 4 tree_5_3_15) = true := by
  decide +kernel

theorem good_tree_5_3_14_l_l_r_r_r : tree_5_3_14_l_l_r_r_r.check (Cache.guardStep 5 3 3 4 tree_5_3_15) = true := by
  exact Cache.check_node (by decide +kernel) good_tree_5_3_14_l_l_r_r_r_l good_tree_5_3_14_l_l_r_r_r_r

theorem good_tree_5_3_14_l_l_r_r : tree_5_3_14_l_l_r_r.check (Cache.guardStep 5 3 3 4 tree_5_3_15) = true := by
  exact Cache.check_node (by decide +kernel) good_tree_5_3_14_l_l_r_r_l good_tree_5_3_14_l_l_r_r_r

theorem good_tree_5_3_14_l_l_r : tree_5_3_14_l_l_r.check (Cache.guardStep 5 3 3 4 tree_5_3_15) = true := by
  exact Cache.check_node (by decide +kernel) good_tree_5_3_14_l_l_r_l good_tree_5_3_14_l_l_r_r

theorem good_tree_5_3_14_l_l : tree_5_3_14_l_l.check (Cache.guardStep 5 3 3 4 tree_5_3_15) = true := by
  exact Cache.check_node (by decide +kernel) good_tree_5_3_14_l_l_l good_tree_5_3_14_l_l_r

theorem good_tree_5_3_14_l_r_l_l_l_l : tree_5_3_14_l_r_l_l_l_l.check (Cache.guardStep 5 3 3 4 tree_5_3_15) = true := by
  decide +kernel

theorem good_tree_5_3_14_l_r_l_l_l_r : tree_5_3_14_l_r_l_l_l_r.check (Cache.guardStep 5 3 3 4 tree_5_3_15) = true := by
  decide +kernel

theorem good_tree_5_3_14_l_r_l_l_l : tree_5_3_14_l_r_l_l_l.check (Cache.guardStep 5 3 3 4 tree_5_3_15) = true := by
  exact Cache.check_node (by decide +kernel) good_tree_5_3_14_l_r_l_l_l_l good_tree_5_3_14_l_r_l_l_l_r

theorem good_tree_5_3_14_l_r_l_l_r_l : tree_5_3_14_l_r_l_l_r_l.check (Cache.guardStep 5 3 3 4 tree_5_3_15) = true := by
  decide +kernel

theorem good_tree_5_3_14_l_r_l_l_r_r : tree_5_3_14_l_r_l_l_r_r.check (Cache.guardStep 5 3 3 4 tree_5_3_15) = true := by
  decide +kernel

theorem good_tree_5_3_14_l_r_l_l_r : tree_5_3_14_l_r_l_l_r.check (Cache.guardStep 5 3 3 4 tree_5_3_15) = true := by
  exact Cache.check_node (by decide +kernel) good_tree_5_3_14_l_r_l_l_r_l good_tree_5_3_14_l_r_l_l_r_r

theorem good_tree_5_3_14_l_r_l_l : tree_5_3_14_l_r_l_l.check (Cache.guardStep 5 3 3 4 tree_5_3_15) = true := by
  exact Cache.check_node (by decide +kernel) good_tree_5_3_14_l_r_l_l_l good_tree_5_3_14_l_r_l_l_r

theorem good_tree_5_3_14_l_r_l_r_l_l : tree_5_3_14_l_r_l_r_l_l.check (Cache.guardStep 5 3 3 4 tree_5_3_15) = true := by
  decide +kernel

theorem good_tree_5_3_14_l_r_l_r_l_r : tree_5_3_14_l_r_l_r_l_r.check (Cache.guardStep 5 3 3 4 tree_5_3_15) = true := by
  decide +kernel

theorem good_tree_5_3_14_l_r_l_r_l : tree_5_3_14_l_r_l_r_l.check (Cache.guardStep 5 3 3 4 tree_5_3_15) = true := by
  exact Cache.check_node (by decide +kernel) good_tree_5_3_14_l_r_l_r_l_l good_tree_5_3_14_l_r_l_r_l_r

theorem good_tree_5_3_14_l_r_l_r_r_l : tree_5_3_14_l_r_l_r_r_l.check (Cache.guardStep 5 3 3 4 tree_5_3_15) = true := by
  decide +kernel

theorem good_tree_5_3_14_l_r_l_r_r_r : tree_5_3_14_l_r_l_r_r_r.check (Cache.guardStep 5 3 3 4 tree_5_3_15) = true := by
  decide +kernel

theorem good_tree_5_3_14_l_r_l_r_r : tree_5_3_14_l_r_l_r_r.check (Cache.guardStep 5 3 3 4 tree_5_3_15) = true := by
  exact Cache.check_node (by decide +kernel) good_tree_5_3_14_l_r_l_r_r_l good_tree_5_3_14_l_r_l_r_r_r

theorem good_tree_5_3_14_l_r_l_r : tree_5_3_14_l_r_l_r.check (Cache.guardStep 5 3 3 4 tree_5_3_15) = true := by
  exact Cache.check_node (by decide +kernel) good_tree_5_3_14_l_r_l_r_l good_tree_5_3_14_l_r_l_r_r

theorem good_tree_5_3_14_l_r_l : tree_5_3_14_l_r_l.check (Cache.guardStep 5 3 3 4 tree_5_3_15) = true := by
  exact Cache.check_node (by decide +kernel) good_tree_5_3_14_l_r_l_l good_tree_5_3_14_l_r_l_r

theorem good_tree_5_3_14_l_r_r_l_l_l : tree_5_3_14_l_r_r_l_l_l.check (Cache.guardStep 5 3 3 4 tree_5_3_15) = true := by
  decide +kernel

theorem good_tree_5_3_14_l_r_r_l_l_r : tree_5_3_14_l_r_r_l_l_r.check (Cache.guardStep 5 3 3 4 tree_5_3_15) = true := by
  decide +kernel

theorem good_tree_5_3_14_l_r_r_l_l : tree_5_3_14_l_r_r_l_l.check (Cache.guardStep 5 3 3 4 tree_5_3_15) = true := by
  exact Cache.check_node (by decide +kernel) good_tree_5_3_14_l_r_r_l_l_l good_tree_5_3_14_l_r_r_l_l_r

theorem good_tree_5_3_14_l_r_r_l_r_l : tree_5_3_14_l_r_r_l_r_l.check (Cache.guardStep 5 3 3 4 tree_5_3_15) = true := by
  decide +kernel

theorem good_tree_5_3_14_l_r_r_l_r_r : tree_5_3_14_l_r_r_l_r_r.check (Cache.guardStep 5 3 3 4 tree_5_3_15) = true := by
  decide +kernel

theorem good_tree_5_3_14_l_r_r_l_r : tree_5_3_14_l_r_r_l_r.check (Cache.guardStep 5 3 3 4 tree_5_3_15) = true := by
  exact Cache.check_node (by decide +kernel) good_tree_5_3_14_l_r_r_l_r_l good_tree_5_3_14_l_r_r_l_r_r

theorem good_tree_5_3_14_l_r_r_l : tree_5_3_14_l_r_r_l.check (Cache.guardStep 5 3 3 4 tree_5_3_15) = true := by
  exact Cache.check_node (by decide +kernel) good_tree_5_3_14_l_r_r_l_l good_tree_5_3_14_l_r_r_l_r

theorem good_tree_5_3_14_l_r_r_r_l_l : tree_5_3_14_l_r_r_r_l_l.check (Cache.guardStep 5 3 3 4 tree_5_3_15) = true := by
  decide +kernel

theorem good_tree_5_3_14_l_r_r_r_l_r : tree_5_3_14_l_r_r_r_l_r.check (Cache.guardStep 5 3 3 4 tree_5_3_15) = true := by
  decide +kernel

theorem good_tree_5_3_14_l_r_r_r_l : tree_5_3_14_l_r_r_r_l.check (Cache.guardStep 5 3 3 4 tree_5_3_15) = true := by
  exact Cache.check_node (by decide +kernel) good_tree_5_3_14_l_r_r_r_l_l good_tree_5_3_14_l_r_r_r_l_r

theorem good_tree_5_3_14_l_r_r_r_r_l : tree_5_3_14_l_r_r_r_r_l.check (Cache.guardStep 5 3 3 4 tree_5_3_15) = true := by
  decide +kernel

theorem good_tree_5_3_14_l_r_r_r_r_r : tree_5_3_14_l_r_r_r_r_r.check (Cache.guardStep 5 3 3 4 tree_5_3_15) = true := by
  decide +kernel

theorem good_tree_5_3_14_l_r_r_r_r : tree_5_3_14_l_r_r_r_r.check (Cache.guardStep 5 3 3 4 tree_5_3_15) = true := by
  exact Cache.check_node (by decide +kernel) good_tree_5_3_14_l_r_r_r_r_l good_tree_5_3_14_l_r_r_r_r_r

theorem good_tree_5_3_14_l_r_r_r : tree_5_3_14_l_r_r_r.check (Cache.guardStep 5 3 3 4 tree_5_3_15) = true := by
  exact Cache.check_node (by decide +kernel) good_tree_5_3_14_l_r_r_r_l good_tree_5_3_14_l_r_r_r_r

theorem good_tree_5_3_14_l_r_r : tree_5_3_14_l_r_r.check (Cache.guardStep 5 3 3 4 tree_5_3_15) = true := by
  exact Cache.check_node (by decide +kernel) good_tree_5_3_14_l_r_r_l good_tree_5_3_14_l_r_r_r

theorem good_tree_5_3_14_l_r : tree_5_3_14_l_r.check (Cache.guardStep 5 3 3 4 tree_5_3_15) = true := by
  exact Cache.check_node (by decide +kernel) good_tree_5_3_14_l_r_l good_tree_5_3_14_l_r_r

theorem good_tree_5_3_14_l : tree_5_3_14_l.check (Cache.guardStep 5 3 3 4 tree_5_3_15) = true := by
  exact Cache.check_node (by decide +kernel) good_tree_5_3_14_l_l good_tree_5_3_14_l_r

theorem good_tree_5_3_14_r_l_l_l_l_l : tree_5_3_14_r_l_l_l_l_l.check (Cache.guardStep 5 3 3 4 tree_5_3_15) = true := by
  decide +kernel

theorem good_tree_5_3_14_r_l_l_l_l_r : tree_5_3_14_r_l_l_l_l_r.check (Cache.guardStep 5 3 3 4 tree_5_3_15) = true := by
  decide +kernel

theorem good_tree_5_3_14_r_l_l_l_l : tree_5_3_14_r_l_l_l_l.check (Cache.guardStep 5 3 3 4 tree_5_3_15) = true := by
  exact Cache.check_node (by decide +kernel) good_tree_5_3_14_r_l_l_l_l_l good_tree_5_3_14_r_l_l_l_l_r

theorem good_tree_5_3_14_r_l_l_l_r_l : tree_5_3_14_r_l_l_l_r_l.check (Cache.guardStep 5 3 3 4 tree_5_3_15) = true := by
  decide +kernel

theorem good_tree_5_3_14_r_l_l_l_r_r : tree_5_3_14_r_l_l_l_r_r.check (Cache.guardStep 5 3 3 4 tree_5_3_15) = true := by
  decide +kernel

theorem good_tree_5_3_14_r_l_l_l_r : tree_5_3_14_r_l_l_l_r.check (Cache.guardStep 5 3 3 4 tree_5_3_15) = true := by
  exact Cache.check_node (by decide +kernel) good_tree_5_3_14_r_l_l_l_r_l good_tree_5_3_14_r_l_l_l_r_r

theorem good_tree_5_3_14_r_l_l_l : tree_5_3_14_r_l_l_l.check (Cache.guardStep 5 3 3 4 tree_5_3_15) = true := by
  exact Cache.check_node (by decide +kernel) good_tree_5_3_14_r_l_l_l_l good_tree_5_3_14_r_l_l_l_r

theorem good_tree_5_3_14_r_l_l_r_l_l : tree_5_3_14_r_l_l_r_l_l.check (Cache.guardStep 5 3 3 4 tree_5_3_15) = true := by
  decide +kernel

theorem good_tree_5_3_14_r_l_l_r_l_r : tree_5_3_14_r_l_l_r_l_r.check (Cache.guardStep 5 3 3 4 tree_5_3_15) = true := by
  decide +kernel

theorem good_tree_5_3_14_r_l_l_r_l : tree_5_3_14_r_l_l_r_l.check (Cache.guardStep 5 3 3 4 tree_5_3_15) = true := by
  exact Cache.check_node (by decide +kernel) good_tree_5_3_14_r_l_l_r_l_l good_tree_5_3_14_r_l_l_r_l_r

theorem good_tree_5_3_14_r_l_l_r_r_l : tree_5_3_14_r_l_l_r_r_l.check (Cache.guardStep 5 3 3 4 tree_5_3_15) = true := by
  decide +kernel

theorem good_tree_5_3_14_r_l_l_r_r_r : tree_5_3_14_r_l_l_r_r_r.check (Cache.guardStep 5 3 3 4 tree_5_3_15) = true := by
  decide +kernel

theorem good_tree_5_3_14_r_l_l_r_r : tree_5_3_14_r_l_l_r_r.check (Cache.guardStep 5 3 3 4 tree_5_3_15) = true := by
  exact Cache.check_node (by decide +kernel) good_tree_5_3_14_r_l_l_r_r_l good_tree_5_3_14_r_l_l_r_r_r

theorem good_tree_5_3_14_r_l_l_r : tree_5_3_14_r_l_l_r.check (Cache.guardStep 5 3 3 4 tree_5_3_15) = true := by
  exact Cache.check_node (by decide +kernel) good_tree_5_3_14_r_l_l_r_l good_tree_5_3_14_r_l_l_r_r

theorem good_tree_5_3_14_r_l_l : tree_5_3_14_r_l_l.check (Cache.guardStep 5 3 3 4 tree_5_3_15) = true := by
  exact Cache.check_node (by decide +kernel) good_tree_5_3_14_r_l_l_l good_tree_5_3_14_r_l_l_r

theorem good_tree_5_3_14_r_l_r_l_l_l : tree_5_3_14_r_l_r_l_l_l.check (Cache.guardStep 5 3 3 4 tree_5_3_15) = true := by
  decide +kernel

theorem good_tree_5_3_14_r_l_r_l_l_r : tree_5_3_14_r_l_r_l_l_r.check (Cache.guardStep 5 3 3 4 tree_5_3_15) = true := by
  decide +kernel

theorem good_tree_5_3_14_r_l_r_l_l : tree_5_3_14_r_l_r_l_l.check (Cache.guardStep 5 3 3 4 tree_5_3_15) = true := by
  exact Cache.check_node (by decide +kernel) good_tree_5_3_14_r_l_r_l_l_l good_tree_5_3_14_r_l_r_l_l_r

theorem good_tree_5_3_14_r_l_r_l_r_l : tree_5_3_14_r_l_r_l_r_l.check (Cache.guardStep 5 3 3 4 tree_5_3_15) = true := by
  decide +kernel

theorem good_tree_5_3_14_r_l_r_l_r_r : tree_5_3_14_r_l_r_l_r_r.check (Cache.guardStep 5 3 3 4 tree_5_3_15) = true := by
  decide +kernel

theorem good_tree_5_3_14_r_l_r_l_r : tree_5_3_14_r_l_r_l_r.check (Cache.guardStep 5 3 3 4 tree_5_3_15) = true := by
  exact Cache.check_node (by decide +kernel) good_tree_5_3_14_r_l_r_l_r_l good_tree_5_3_14_r_l_r_l_r_r

theorem good_tree_5_3_14_r_l_r_l : tree_5_3_14_r_l_r_l.check (Cache.guardStep 5 3 3 4 tree_5_3_15) = true := by
  exact Cache.check_node (by decide +kernel) good_tree_5_3_14_r_l_r_l_l good_tree_5_3_14_r_l_r_l_r

theorem good_tree_5_3_14_r_l_r_r_l_l : tree_5_3_14_r_l_r_r_l_l.check (Cache.guardStep 5 3 3 4 tree_5_3_15) = true := by
  decide +kernel

theorem good_tree_5_3_14_r_l_r_r_l_r : tree_5_3_14_r_l_r_r_l_r.check (Cache.guardStep 5 3 3 4 tree_5_3_15) = true := by
  decide +kernel

theorem good_tree_5_3_14_r_l_r_r_l : tree_5_3_14_r_l_r_r_l.check (Cache.guardStep 5 3 3 4 tree_5_3_15) = true := by
  exact Cache.check_node (by decide +kernel) good_tree_5_3_14_r_l_r_r_l_l good_tree_5_3_14_r_l_r_r_l_r

theorem good_tree_5_3_14_r_l_r_r_r_l : tree_5_3_14_r_l_r_r_r_l.check (Cache.guardStep 5 3 3 4 tree_5_3_15) = true := by
  decide +kernel

theorem good_tree_5_3_14_r_l_r_r_r_r : tree_5_3_14_r_l_r_r_r_r.check (Cache.guardStep 5 3 3 4 tree_5_3_15) = true := by
  decide +kernel

theorem good_tree_5_3_14_r_l_r_r_r : tree_5_3_14_r_l_r_r_r.check (Cache.guardStep 5 3 3 4 tree_5_3_15) = true := by
  exact Cache.check_node (by decide +kernel) good_tree_5_3_14_r_l_r_r_r_l good_tree_5_3_14_r_l_r_r_r_r

theorem good_tree_5_3_14_r_l_r_r : tree_5_3_14_r_l_r_r.check (Cache.guardStep 5 3 3 4 tree_5_3_15) = true := by
  exact Cache.check_node (by decide +kernel) good_tree_5_3_14_r_l_r_r_l good_tree_5_3_14_r_l_r_r_r

theorem good_tree_5_3_14_r_l_r : tree_5_3_14_r_l_r.check (Cache.guardStep 5 3 3 4 tree_5_3_15) = true := by
  exact Cache.check_node (by decide +kernel) good_tree_5_3_14_r_l_r_l good_tree_5_3_14_r_l_r_r

theorem good_tree_5_3_14_r_l : tree_5_3_14_r_l.check (Cache.guardStep 5 3 3 4 tree_5_3_15) = true := by
  exact Cache.check_node (by decide +kernel) good_tree_5_3_14_r_l_l good_tree_5_3_14_r_l_r

theorem good_tree_5_3_14_r_r_l_l_l_l : tree_5_3_14_r_r_l_l_l_l.check (Cache.guardStep 5 3 3 4 tree_5_3_15) = true := by
  decide +kernel

theorem good_tree_5_3_14_r_r_l_l_l_r : tree_5_3_14_r_r_l_l_l_r.check (Cache.guardStep 5 3 3 4 tree_5_3_15) = true := by
  decide +kernel

theorem good_tree_5_3_14_r_r_l_l_l : tree_5_3_14_r_r_l_l_l.check (Cache.guardStep 5 3 3 4 tree_5_3_15) = true := by
  exact Cache.check_node (by decide +kernel) good_tree_5_3_14_r_r_l_l_l_l good_tree_5_3_14_r_r_l_l_l_r

theorem good_tree_5_3_14_r_r_l_l_r_l : tree_5_3_14_r_r_l_l_r_l.check (Cache.guardStep 5 3 3 4 tree_5_3_15) = true := by
  decide +kernel

theorem good_tree_5_3_14_r_r_l_l_r_r : tree_5_3_14_r_r_l_l_r_r.check (Cache.guardStep 5 3 3 4 tree_5_3_15) = true := by
  decide +kernel

theorem good_tree_5_3_14_r_r_l_l_r : tree_5_3_14_r_r_l_l_r.check (Cache.guardStep 5 3 3 4 tree_5_3_15) = true := by
  exact Cache.check_node (by decide +kernel) good_tree_5_3_14_r_r_l_l_r_l good_tree_5_3_14_r_r_l_l_r_r

theorem good_tree_5_3_14_r_r_l_l : tree_5_3_14_r_r_l_l.check (Cache.guardStep 5 3 3 4 tree_5_3_15) = true := by
  exact Cache.check_node (by decide +kernel) good_tree_5_3_14_r_r_l_l_l good_tree_5_3_14_r_r_l_l_r

theorem good_tree_5_3_14_r_r_l_r_l_l : tree_5_3_14_r_r_l_r_l_l.check (Cache.guardStep 5 3 3 4 tree_5_3_15) = true := by
  decide +kernel

theorem good_tree_5_3_14_r_r_l_r_l_r : tree_5_3_14_r_r_l_r_l_r.check (Cache.guardStep 5 3 3 4 tree_5_3_15) = true := by
  decide +kernel

theorem good_tree_5_3_14_r_r_l_r_l : tree_5_3_14_r_r_l_r_l.check (Cache.guardStep 5 3 3 4 tree_5_3_15) = true := by
  exact Cache.check_node (by decide +kernel) good_tree_5_3_14_r_r_l_r_l_l good_tree_5_3_14_r_r_l_r_l_r

theorem good_tree_5_3_14_r_r_l_r_r_l : tree_5_3_14_r_r_l_r_r_l.check (Cache.guardStep 5 3 3 4 tree_5_3_15) = true := by
  decide +kernel

theorem good_tree_5_3_14_r_r_l_r_r_r : tree_5_3_14_r_r_l_r_r_r.check (Cache.guardStep 5 3 3 4 tree_5_3_15) = true := by
  decide +kernel

theorem good_tree_5_3_14_r_r_l_r_r : tree_5_3_14_r_r_l_r_r.check (Cache.guardStep 5 3 3 4 tree_5_3_15) = true := by
  exact Cache.check_node (by decide +kernel) good_tree_5_3_14_r_r_l_r_r_l good_tree_5_3_14_r_r_l_r_r_r

theorem good_tree_5_3_14_r_r_l_r : tree_5_3_14_r_r_l_r.check (Cache.guardStep 5 3 3 4 tree_5_3_15) = true := by
  exact Cache.check_node (by decide +kernel) good_tree_5_3_14_r_r_l_r_l good_tree_5_3_14_r_r_l_r_r

theorem good_tree_5_3_14_r_r_l : tree_5_3_14_r_r_l.check (Cache.guardStep 5 3 3 4 tree_5_3_15) = true := by
  exact Cache.check_node (by decide +kernel) good_tree_5_3_14_r_r_l_l good_tree_5_3_14_r_r_l_r

theorem good_tree_5_3_14_r_r_r_l_l_l : tree_5_3_14_r_r_r_l_l_l.check (Cache.guardStep 5 3 3 4 tree_5_3_15) = true := by
  decide +kernel

theorem good_tree_5_3_14_r_r_r_l_l_r : tree_5_3_14_r_r_r_l_l_r.check (Cache.guardStep 5 3 3 4 tree_5_3_15) = true := by
  decide +kernel

theorem good_tree_5_3_14_r_r_r_l_l : tree_5_3_14_r_r_r_l_l.check (Cache.guardStep 5 3 3 4 tree_5_3_15) = true := by
  exact Cache.check_node (by decide +kernel) good_tree_5_3_14_r_r_r_l_l_l good_tree_5_3_14_r_r_r_l_l_r

theorem good_tree_5_3_14_r_r_r_l_r_l : tree_5_3_14_r_r_r_l_r_l.check (Cache.guardStep 5 3 3 4 tree_5_3_15) = true := by
  decide +kernel

theorem good_tree_5_3_14_r_r_r_l_r_r : tree_5_3_14_r_r_r_l_r_r.check (Cache.guardStep 5 3 3 4 tree_5_3_15) = true := by
  decide +kernel

theorem good_tree_5_3_14_r_r_r_l_r : tree_5_3_14_r_r_r_l_r.check (Cache.guardStep 5 3 3 4 tree_5_3_15) = true := by
  exact Cache.check_node (by decide +kernel) good_tree_5_3_14_r_r_r_l_r_l good_tree_5_3_14_r_r_r_l_r_r

theorem good_tree_5_3_14_r_r_r_l : tree_5_3_14_r_r_r_l.check (Cache.guardStep 5 3 3 4 tree_5_3_15) = true := by
  exact Cache.check_node (by decide +kernel) good_tree_5_3_14_r_r_r_l_l good_tree_5_3_14_r_r_r_l_r

theorem good_tree_5_3_14_r_r_r_r_l_l : tree_5_3_14_r_r_r_r_l_l.check (Cache.guardStep 5 3 3 4 tree_5_3_15) = true := by
  decide +kernel

theorem good_tree_5_3_14_r_r_r_r_l_r : tree_5_3_14_r_r_r_r_l_r.check (Cache.guardStep 5 3 3 4 tree_5_3_15) = true := by
  decide +kernel

theorem good_tree_5_3_14_r_r_r_r_l : tree_5_3_14_r_r_r_r_l.check (Cache.guardStep 5 3 3 4 tree_5_3_15) = true := by
  exact Cache.check_node (by decide +kernel) good_tree_5_3_14_r_r_r_r_l_l good_tree_5_3_14_r_r_r_r_l_r

theorem good_tree_5_3_14_r_r_r_r_r_l : tree_5_3_14_r_r_r_r_r_l.check (Cache.guardStep 5 3 3 4 tree_5_3_15) = true := by
  decide +kernel

theorem good_tree_5_3_14_r_r_r_r_r_r : tree_5_3_14_r_r_r_r_r_r.check (Cache.guardStep 5 3 3 4 tree_5_3_15) = true := by
  decide +kernel

theorem good_tree_5_3_14_r_r_r_r_r : tree_5_3_14_r_r_r_r_r.check (Cache.guardStep 5 3 3 4 tree_5_3_15) = true := by
  exact Cache.check_node (by decide +kernel) good_tree_5_3_14_r_r_r_r_r_l good_tree_5_3_14_r_r_r_r_r_r

theorem good_tree_5_3_14_r_r_r_r : tree_5_3_14_r_r_r_r.check (Cache.guardStep 5 3 3 4 tree_5_3_15) = true := by
  exact Cache.check_node (by decide +kernel) good_tree_5_3_14_r_r_r_r_l good_tree_5_3_14_r_r_r_r_r

theorem good_tree_5_3_14_r_r_r : tree_5_3_14_r_r_r.check (Cache.guardStep 5 3 3 4 tree_5_3_15) = true := by
  exact Cache.check_node (by decide +kernel) good_tree_5_3_14_r_r_r_l good_tree_5_3_14_r_r_r_r

theorem good_tree_5_3_14_r_r : tree_5_3_14_r_r.check (Cache.guardStep 5 3 3 4 tree_5_3_15) = true := by
  exact Cache.check_node (by decide +kernel) good_tree_5_3_14_r_r_l good_tree_5_3_14_r_r_r

theorem good_tree_5_3_14_r : tree_5_3_14_r.check (Cache.guardStep 5 3 3 4 tree_5_3_15) = true := by
  exact Cache.check_node (by decide +kernel) good_tree_5_3_14_r_l good_tree_5_3_14_r_r

theorem good_tree_5_3_14 : tree_5_3_14.check (Cache.guardStep 5 3 3 4 tree_5_3_15) = true := by
  exact Cache.check_node (by decide +kernel) good_tree_5_3_14_l good_tree_5_3_14_r

theorem good_tree_5_3_13_l_l_l_l_l : tree_5_3_13_l_l_l_l_l.check (Cache.guardStep 5 3 3 3 tree_5_3_14) = true := by
  decide +kernel

theorem good_tree_5_3_13_l_l_l_l_r : tree_5_3_13_l_l_l_l_r.check (Cache.guardStep 5 3 3 3 tree_5_3_14) = true := by
  decide +kernel

theorem good_tree_5_3_13_l_l_l_l : tree_5_3_13_l_l_l_l.check (Cache.guardStep 5 3 3 3 tree_5_3_14) = true := by
  exact Cache.check_node (by decide +kernel) good_tree_5_3_13_l_l_l_l_l good_tree_5_3_13_l_l_l_l_r

theorem good_tree_5_3_13_l_l_l_r_l : tree_5_3_13_l_l_l_r_l.check (Cache.guardStep 5 3 3 3 tree_5_3_14) = true := by
  decide +kernel

theorem good_tree_5_3_13_l_l_l_r_r : tree_5_3_13_l_l_l_r_r.check (Cache.guardStep 5 3 3 3 tree_5_3_14) = true := by
  decide +kernel

theorem good_tree_5_3_13_l_l_l_r : tree_5_3_13_l_l_l_r.check (Cache.guardStep 5 3 3 3 tree_5_3_14) = true := by
  exact Cache.check_node (by decide +kernel) good_tree_5_3_13_l_l_l_r_l good_tree_5_3_13_l_l_l_r_r

theorem good_tree_5_3_13_l_l_l : tree_5_3_13_l_l_l.check (Cache.guardStep 5 3 3 3 tree_5_3_14) = true := by
  exact Cache.check_node (by decide +kernel) good_tree_5_3_13_l_l_l_l good_tree_5_3_13_l_l_l_r

theorem good_tree_5_3_13_l_l_r_l_l : tree_5_3_13_l_l_r_l_l.check (Cache.guardStep 5 3 3 3 tree_5_3_14) = true := by
  decide +kernel

theorem good_tree_5_3_13_l_l_r_l_r : tree_5_3_13_l_l_r_l_r.check (Cache.guardStep 5 3 3 3 tree_5_3_14) = true := by
  decide +kernel

theorem good_tree_5_3_13_l_l_r_l : tree_5_3_13_l_l_r_l.check (Cache.guardStep 5 3 3 3 tree_5_3_14) = true := by
  exact Cache.check_node (by decide +kernel) good_tree_5_3_13_l_l_r_l_l good_tree_5_3_13_l_l_r_l_r

theorem good_tree_5_3_13_l_l_r_r_l : tree_5_3_13_l_l_r_r_l.check (Cache.guardStep 5 3 3 3 tree_5_3_14) = true := by
  decide +kernel

theorem good_tree_5_3_13_l_l_r_r_r : tree_5_3_13_l_l_r_r_r.check (Cache.guardStep 5 3 3 3 tree_5_3_14) = true := by
  decide +kernel

theorem good_tree_5_3_13_l_l_r_r : tree_5_3_13_l_l_r_r.check (Cache.guardStep 5 3 3 3 tree_5_3_14) = true := by
  exact Cache.check_node (by decide +kernel) good_tree_5_3_13_l_l_r_r_l good_tree_5_3_13_l_l_r_r_r

theorem good_tree_5_3_13_l_l_r : tree_5_3_13_l_l_r.check (Cache.guardStep 5 3 3 3 tree_5_3_14) = true := by
  exact Cache.check_node (by decide +kernel) good_tree_5_3_13_l_l_r_l good_tree_5_3_13_l_l_r_r

theorem good_tree_5_3_13_l_l : tree_5_3_13_l_l.check (Cache.guardStep 5 3 3 3 tree_5_3_14) = true := by
  exact Cache.check_node (by decide +kernel) good_tree_5_3_13_l_l_l good_tree_5_3_13_l_l_r

theorem good_tree_5_3_13_l_r_l_l_l : tree_5_3_13_l_r_l_l_l.check (Cache.guardStep 5 3 3 3 tree_5_3_14) = true := by
  decide +kernel

theorem good_tree_5_3_13_l_r_l_l_r : tree_5_3_13_l_r_l_l_r.check (Cache.guardStep 5 3 3 3 tree_5_3_14) = true := by
  decide +kernel

theorem good_tree_5_3_13_l_r_l_l : tree_5_3_13_l_r_l_l.check (Cache.guardStep 5 3 3 3 tree_5_3_14) = true := by
  exact Cache.check_node (by decide +kernel) good_tree_5_3_13_l_r_l_l_l good_tree_5_3_13_l_r_l_l_r

theorem good_tree_5_3_13_l_r_l_r_l : tree_5_3_13_l_r_l_r_l.check (Cache.guardStep 5 3 3 3 tree_5_3_14) = true := by
  decide +kernel

theorem good_tree_5_3_13_l_r_l_r_r : tree_5_3_13_l_r_l_r_r.check (Cache.guardStep 5 3 3 3 tree_5_3_14) = true := by
  decide +kernel

theorem good_tree_5_3_13_l_r_l_r : tree_5_3_13_l_r_l_r.check (Cache.guardStep 5 3 3 3 tree_5_3_14) = true := by
  exact Cache.check_node (by decide +kernel) good_tree_5_3_13_l_r_l_r_l good_tree_5_3_13_l_r_l_r_r

theorem good_tree_5_3_13_l_r_l : tree_5_3_13_l_r_l.check (Cache.guardStep 5 3 3 3 tree_5_3_14) = true := by
  exact Cache.check_node (by decide +kernel) good_tree_5_3_13_l_r_l_l good_tree_5_3_13_l_r_l_r

theorem good_tree_5_3_13_l_r_r_l_l : tree_5_3_13_l_r_r_l_l.check (Cache.guardStep 5 3 3 3 tree_5_3_14) = true := by
  decide +kernel

theorem good_tree_5_3_13_l_r_r_l_r : tree_5_3_13_l_r_r_l_r.check (Cache.guardStep 5 3 3 3 tree_5_3_14) = true := by
  decide +kernel

theorem good_tree_5_3_13_l_r_r_l : tree_5_3_13_l_r_r_l.check (Cache.guardStep 5 3 3 3 tree_5_3_14) = true := by
  exact Cache.check_node (by decide +kernel) good_tree_5_3_13_l_r_r_l_l good_tree_5_3_13_l_r_r_l_r

theorem good_tree_5_3_13_l_r_r_r_l : tree_5_3_13_l_r_r_r_l.check (Cache.guardStep 5 3 3 3 tree_5_3_14) = true := by
  decide +kernel

theorem good_tree_5_3_13_l_r_r_r_r : tree_5_3_13_l_r_r_r_r.check (Cache.guardStep 5 3 3 3 tree_5_3_14) = true := by
  decide +kernel

theorem good_tree_5_3_13_l_r_r_r : tree_5_3_13_l_r_r_r.check (Cache.guardStep 5 3 3 3 tree_5_3_14) = true := by
  exact Cache.check_node (by decide +kernel) good_tree_5_3_13_l_r_r_r_l good_tree_5_3_13_l_r_r_r_r

theorem good_tree_5_3_13_l_r_r : tree_5_3_13_l_r_r.check (Cache.guardStep 5 3 3 3 tree_5_3_14) = true := by
  exact Cache.check_node (by decide +kernel) good_tree_5_3_13_l_r_r_l good_tree_5_3_13_l_r_r_r

theorem good_tree_5_3_13_l_r : tree_5_3_13_l_r.check (Cache.guardStep 5 3 3 3 tree_5_3_14) = true := by
  exact Cache.check_node (by decide +kernel) good_tree_5_3_13_l_r_l good_tree_5_3_13_l_r_r

theorem good_tree_5_3_13_l : tree_5_3_13_l.check (Cache.guardStep 5 3 3 3 tree_5_3_14) = true := by
  exact Cache.check_node (by decide +kernel) good_tree_5_3_13_l_l good_tree_5_3_13_l_r

theorem good_tree_5_3_13_r_l_l_l_l : tree_5_3_13_r_l_l_l_l.check (Cache.guardStep 5 3 3 3 tree_5_3_14) = true := by
  decide +kernel

theorem good_tree_5_3_13_r_l_l_l_r : tree_5_3_13_r_l_l_l_r.check (Cache.guardStep 5 3 3 3 tree_5_3_14) = true := by
  decide +kernel

theorem good_tree_5_3_13_r_l_l_l : tree_5_3_13_r_l_l_l.check (Cache.guardStep 5 3 3 3 tree_5_3_14) = true := by
  exact Cache.check_node (by decide +kernel) good_tree_5_3_13_r_l_l_l_l good_tree_5_3_13_r_l_l_l_r

theorem good_tree_5_3_13_r_l_l_r_l : tree_5_3_13_r_l_l_r_l.check (Cache.guardStep 5 3 3 3 tree_5_3_14) = true := by
  decide +kernel

theorem good_tree_5_3_13_r_l_l_r_r : tree_5_3_13_r_l_l_r_r.check (Cache.guardStep 5 3 3 3 tree_5_3_14) = true := by
  decide +kernel

theorem good_tree_5_3_13_r_l_l_r : tree_5_3_13_r_l_l_r.check (Cache.guardStep 5 3 3 3 tree_5_3_14) = true := by
  exact Cache.check_node (by decide +kernel) good_tree_5_3_13_r_l_l_r_l good_tree_5_3_13_r_l_l_r_r

theorem good_tree_5_3_13_r_l_l : tree_5_3_13_r_l_l.check (Cache.guardStep 5 3 3 3 tree_5_3_14) = true := by
  exact Cache.check_node (by decide +kernel) good_tree_5_3_13_r_l_l_l good_tree_5_3_13_r_l_l_r

theorem good_tree_5_3_13_r_l_r_l_l : tree_5_3_13_r_l_r_l_l.check (Cache.guardStep 5 3 3 3 tree_5_3_14) = true := by
  decide +kernel

theorem good_tree_5_3_13_r_l_r_l_r : tree_5_3_13_r_l_r_l_r.check (Cache.guardStep 5 3 3 3 tree_5_3_14) = true := by
  decide +kernel

theorem good_tree_5_3_13_r_l_r_l : tree_5_3_13_r_l_r_l.check (Cache.guardStep 5 3 3 3 tree_5_3_14) = true := by
  exact Cache.check_node (by decide +kernel) good_tree_5_3_13_r_l_r_l_l good_tree_5_3_13_r_l_r_l_r

theorem good_tree_5_3_13_r_l_r_r_l : tree_5_3_13_r_l_r_r_l.check (Cache.guardStep 5 3 3 3 tree_5_3_14) = true := by
  decide +kernel

theorem good_tree_5_3_13_r_l_r_r_r : tree_5_3_13_r_l_r_r_r.check (Cache.guardStep 5 3 3 3 tree_5_3_14) = true := by
  decide +kernel

theorem good_tree_5_3_13_r_l_r_r : tree_5_3_13_r_l_r_r.check (Cache.guardStep 5 3 3 3 tree_5_3_14) = true := by
  exact Cache.check_node (by decide +kernel) good_tree_5_3_13_r_l_r_r_l good_tree_5_3_13_r_l_r_r_r

theorem good_tree_5_3_13_r_l_r : tree_5_3_13_r_l_r.check (Cache.guardStep 5 3 3 3 tree_5_3_14) = true := by
  exact Cache.check_node (by decide +kernel) good_tree_5_3_13_r_l_r_l good_tree_5_3_13_r_l_r_r

theorem good_tree_5_3_13_r_l : tree_5_3_13_r_l.check (Cache.guardStep 5 3 3 3 tree_5_3_14) = true := by
  exact Cache.check_node (by decide +kernel) good_tree_5_3_13_r_l_l good_tree_5_3_13_r_l_r

theorem good_tree_5_3_13_r_r_l_l_l : tree_5_3_13_r_r_l_l_l.check (Cache.guardStep 5 3 3 3 tree_5_3_14) = true := by
  decide +kernel

theorem good_tree_5_3_13_r_r_l_l_r : tree_5_3_13_r_r_l_l_r.check (Cache.guardStep 5 3 3 3 tree_5_3_14) = true := by
  decide +kernel

theorem good_tree_5_3_13_r_r_l_l : tree_5_3_13_r_r_l_l.check (Cache.guardStep 5 3 3 3 tree_5_3_14) = true := by
  exact Cache.check_node (by decide +kernel) good_tree_5_3_13_r_r_l_l_l good_tree_5_3_13_r_r_l_l_r

theorem good_tree_5_3_13_r_r_l_r_l : tree_5_3_13_r_r_l_r_l.check (Cache.guardStep 5 3 3 3 tree_5_3_14) = true := by
  decide +kernel

theorem good_tree_5_3_13_r_r_l_r_r : tree_5_3_13_r_r_l_r_r.check (Cache.guardStep 5 3 3 3 tree_5_3_14) = true := by
  decide +kernel

theorem good_tree_5_3_13_r_r_l_r : tree_5_3_13_r_r_l_r.check (Cache.guardStep 5 3 3 3 tree_5_3_14) = true := by
  exact Cache.check_node (by decide +kernel) good_tree_5_3_13_r_r_l_r_l good_tree_5_3_13_r_r_l_r_r

theorem good_tree_5_3_13_r_r_l : tree_5_3_13_r_r_l.check (Cache.guardStep 5 3 3 3 tree_5_3_14) = true := by
  exact Cache.check_node (by decide +kernel) good_tree_5_3_13_r_r_l_l good_tree_5_3_13_r_r_l_r

theorem good_tree_5_3_13_r_r_r_l_l : tree_5_3_13_r_r_r_l_l.check (Cache.guardStep 5 3 3 3 tree_5_3_14) = true := by
  decide +kernel

theorem good_tree_5_3_13_r_r_r_l_r : tree_5_3_13_r_r_r_l_r.check (Cache.guardStep 5 3 3 3 tree_5_3_14) = true := by
  decide +kernel

theorem good_tree_5_3_13_r_r_r_l : tree_5_3_13_r_r_r_l.check (Cache.guardStep 5 3 3 3 tree_5_3_14) = true := by
  exact Cache.check_node (by decide +kernel) good_tree_5_3_13_r_r_r_l_l good_tree_5_3_13_r_r_r_l_r

theorem good_tree_5_3_13_r_r_r_r_l : tree_5_3_13_r_r_r_r_l.check (Cache.guardStep 5 3 3 3 tree_5_3_14) = true := by
  decide +kernel

theorem good_tree_5_3_13_r_r_r_r_r : tree_5_3_13_r_r_r_r_r.check (Cache.guardStep 5 3 3 3 tree_5_3_14) = true := by
  decide +kernel

theorem good_tree_5_3_13_r_r_r_r : tree_5_3_13_r_r_r_r.check (Cache.guardStep 5 3 3 3 tree_5_3_14) = true := by
  exact Cache.check_node (by decide +kernel) good_tree_5_3_13_r_r_r_r_l good_tree_5_3_13_r_r_r_r_r

theorem good_tree_5_3_13_r_r_r : tree_5_3_13_r_r_r.check (Cache.guardStep 5 3 3 3 tree_5_3_14) = true := by
  exact Cache.check_node (by decide +kernel) good_tree_5_3_13_r_r_r_l good_tree_5_3_13_r_r_r_r

theorem good_tree_5_3_13_r_r : tree_5_3_13_r_r.check (Cache.guardStep 5 3 3 3 tree_5_3_14) = true := by
  exact Cache.check_node (by decide +kernel) good_tree_5_3_13_r_r_l good_tree_5_3_13_r_r_r

theorem good_tree_5_3_13_r : tree_5_3_13_r.check (Cache.guardStep 5 3 3 3 tree_5_3_14) = true := by
  exact Cache.check_node (by decide +kernel) good_tree_5_3_13_r_l good_tree_5_3_13_r_r

theorem good_tree_5_3_13 : tree_5_3_13.check (Cache.guardStep 5 3 3 3 tree_5_3_14) = true := by
  exact Cache.check_node (by decide +kernel) good_tree_5_3_13_l good_tree_5_3_13_r

theorem good_tree_5_3_12_l_l_l_l_l : tree_5_3_12_l_l_l_l_l.check (Cache.guardStep 5 3 3 2 tree_5_3_13) = true := by
  decide +kernel

theorem good_tree_5_3_12_l_l_l_l_r : tree_5_3_12_l_l_l_l_r.check (Cache.guardStep 5 3 3 2 tree_5_3_13) = true := by
  decide +kernel

theorem good_tree_5_3_12_l_l_l_l : tree_5_3_12_l_l_l_l.check (Cache.guardStep 5 3 3 2 tree_5_3_13) = true := by
  exact Cache.check_node (by decide +kernel) good_tree_5_3_12_l_l_l_l_l good_tree_5_3_12_l_l_l_l_r

theorem good_tree_5_3_12_l_l_l_r_l : tree_5_3_12_l_l_l_r_l.check (Cache.guardStep 5 3 3 2 tree_5_3_13) = true := by
  decide +kernel

theorem good_tree_5_3_12_l_l_l_r_r : tree_5_3_12_l_l_l_r_r.check (Cache.guardStep 5 3 3 2 tree_5_3_13) = true := by
  decide +kernel

theorem good_tree_5_3_12_l_l_l_r : tree_5_3_12_l_l_l_r.check (Cache.guardStep 5 3 3 2 tree_5_3_13) = true := by
  exact Cache.check_node (by decide +kernel) good_tree_5_3_12_l_l_l_r_l good_tree_5_3_12_l_l_l_r_r

theorem good_tree_5_3_12_l_l_l : tree_5_3_12_l_l_l.check (Cache.guardStep 5 3 3 2 tree_5_3_13) = true := by
  exact Cache.check_node (by decide +kernel) good_tree_5_3_12_l_l_l_l good_tree_5_3_12_l_l_l_r

theorem good_tree_5_3_12_l_l_r_l_l : tree_5_3_12_l_l_r_l_l.check (Cache.guardStep 5 3 3 2 tree_5_3_13) = true := by
  decide +kernel

theorem good_tree_5_3_12_l_l_r_l_r : tree_5_3_12_l_l_r_l_r.check (Cache.guardStep 5 3 3 2 tree_5_3_13) = true := by
  decide +kernel

theorem good_tree_5_3_12_l_l_r_l : tree_5_3_12_l_l_r_l.check (Cache.guardStep 5 3 3 2 tree_5_3_13) = true := by
  exact Cache.check_node (by decide +kernel) good_tree_5_3_12_l_l_r_l_l good_tree_5_3_12_l_l_r_l_r

theorem good_tree_5_3_12_l_l_r_r_l : tree_5_3_12_l_l_r_r_l.check (Cache.guardStep 5 3 3 2 tree_5_3_13) = true := by
  decide +kernel

theorem good_tree_5_3_12_l_l_r_r_r : tree_5_3_12_l_l_r_r_r.check (Cache.guardStep 5 3 3 2 tree_5_3_13) = true := by
  decide +kernel

theorem good_tree_5_3_12_l_l_r_r : tree_5_3_12_l_l_r_r.check (Cache.guardStep 5 3 3 2 tree_5_3_13) = true := by
  exact Cache.check_node (by decide +kernel) good_tree_5_3_12_l_l_r_r_l good_tree_5_3_12_l_l_r_r_r

theorem good_tree_5_3_12_l_l_r : tree_5_3_12_l_l_r.check (Cache.guardStep 5 3 3 2 tree_5_3_13) = true := by
  exact Cache.check_node (by decide +kernel) good_tree_5_3_12_l_l_r_l good_tree_5_3_12_l_l_r_r

theorem good_tree_5_3_12_l_l : tree_5_3_12_l_l.check (Cache.guardStep 5 3 3 2 tree_5_3_13) = true := by
  exact Cache.check_node (by decide +kernel) good_tree_5_3_12_l_l_l good_tree_5_3_12_l_l_r

theorem good_tree_5_3_12_l_r_l_l_l : tree_5_3_12_l_r_l_l_l.check (Cache.guardStep 5 3 3 2 tree_5_3_13) = true := by
  decide +kernel

theorem good_tree_5_3_12_l_r_l_l_r : tree_5_3_12_l_r_l_l_r.check (Cache.guardStep 5 3 3 2 tree_5_3_13) = true := by
  decide +kernel

theorem good_tree_5_3_12_l_r_l_l : tree_5_3_12_l_r_l_l.check (Cache.guardStep 5 3 3 2 tree_5_3_13) = true := by
  exact Cache.check_node (by decide +kernel) good_tree_5_3_12_l_r_l_l_l good_tree_5_3_12_l_r_l_l_r

theorem good_tree_5_3_12_l_r_l_r_l : tree_5_3_12_l_r_l_r_l.check (Cache.guardStep 5 3 3 2 tree_5_3_13) = true := by
  decide +kernel

theorem good_tree_5_3_12_l_r_l_r_r : tree_5_3_12_l_r_l_r_r.check (Cache.guardStep 5 3 3 2 tree_5_3_13) = true := by
  decide +kernel

theorem good_tree_5_3_12_l_r_l_r : tree_5_3_12_l_r_l_r.check (Cache.guardStep 5 3 3 2 tree_5_3_13) = true := by
  exact Cache.check_node (by decide +kernel) good_tree_5_3_12_l_r_l_r_l good_tree_5_3_12_l_r_l_r_r

theorem good_tree_5_3_12_l_r_l : tree_5_3_12_l_r_l.check (Cache.guardStep 5 3 3 2 tree_5_3_13) = true := by
  exact Cache.check_node (by decide +kernel) good_tree_5_3_12_l_r_l_l good_tree_5_3_12_l_r_l_r

theorem good_tree_5_3_12_l_r_r_l_l : tree_5_3_12_l_r_r_l_l.check (Cache.guardStep 5 3 3 2 tree_5_3_13) = true := by
  decide +kernel

theorem good_tree_5_3_12_l_r_r_l_r : tree_5_3_12_l_r_r_l_r.check (Cache.guardStep 5 3 3 2 tree_5_3_13) = true := by
  decide +kernel

theorem good_tree_5_3_12_l_r_r_l : tree_5_3_12_l_r_r_l.check (Cache.guardStep 5 3 3 2 tree_5_3_13) = true := by
  exact Cache.check_node (by decide +kernel) good_tree_5_3_12_l_r_r_l_l good_tree_5_3_12_l_r_r_l_r

theorem good_tree_5_3_12_l_r_r_r_l : tree_5_3_12_l_r_r_r_l.check (Cache.guardStep 5 3 3 2 tree_5_3_13) = true := by
  decide +kernel

theorem good_tree_5_3_12_l_r_r_r_r : tree_5_3_12_l_r_r_r_r.check (Cache.guardStep 5 3 3 2 tree_5_3_13) = true := by
  decide +kernel

theorem good_tree_5_3_12_l_r_r_r : tree_5_3_12_l_r_r_r.check (Cache.guardStep 5 3 3 2 tree_5_3_13) = true := by
  exact Cache.check_node (by decide +kernel) good_tree_5_3_12_l_r_r_r_l good_tree_5_3_12_l_r_r_r_r

theorem good_tree_5_3_12_l_r_r : tree_5_3_12_l_r_r.check (Cache.guardStep 5 3 3 2 tree_5_3_13) = true := by
  exact Cache.check_node (by decide +kernel) good_tree_5_3_12_l_r_r_l good_tree_5_3_12_l_r_r_r

theorem good_tree_5_3_12_l_r : tree_5_3_12_l_r.check (Cache.guardStep 5 3 3 2 tree_5_3_13) = true := by
  exact Cache.check_node (by decide +kernel) good_tree_5_3_12_l_r_l good_tree_5_3_12_l_r_r

theorem good_tree_5_3_12_l : tree_5_3_12_l.check (Cache.guardStep 5 3 3 2 tree_5_3_13) = true := by
  exact Cache.check_node (by decide +kernel) good_tree_5_3_12_l_l good_tree_5_3_12_l_r

theorem good_tree_5_3_12_r_l_l_l_l : tree_5_3_12_r_l_l_l_l.check (Cache.guardStep 5 3 3 2 tree_5_3_13) = true := by
  decide +kernel

theorem good_tree_5_3_12_r_l_l_l_r : tree_5_3_12_r_l_l_l_r.check (Cache.guardStep 5 3 3 2 tree_5_3_13) = true := by
  decide +kernel

theorem good_tree_5_3_12_r_l_l_l : tree_5_3_12_r_l_l_l.check (Cache.guardStep 5 3 3 2 tree_5_3_13) = true := by
  exact Cache.check_node (by decide +kernel) good_tree_5_3_12_r_l_l_l_l good_tree_5_3_12_r_l_l_l_r

theorem good_tree_5_3_12_r_l_l_r_l : tree_5_3_12_r_l_l_r_l.check (Cache.guardStep 5 3 3 2 tree_5_3_13) = true := by
  decide +kernel

theorem good_tree_5_3_12_r_l_l_r_r : tree_5_3_12_r_l_l_r_r.check (Cache.guardStep 5 3 3 2 tree_5_3_13) = true := by
  decide +kernel

theorem good_tree_5_3_12_r_l_l_r : tree_5_3_12_r_l_l_r.check (Cache.guardStep 5 3 3 2 tree_5_3_13) = true := by
  exact Cache.check_node (by decide +kernel) good_tree_5_3_12_r_l_l_r_l good_tree_5_3_12_r_l_l_r_r

theorem good_tree_5_3_12_r_l_l : tree_5_3_12_r_l_l.check (Cache.guardStep 5 3 3 2 tree_5_3_13) = true := by
  exact Cache.check_node (by decide +kernel) good_tree_5_3_12_r_l_l_l good_tree_5_3_12_r_l_l_r

theorem good_tree_5_3_12_r_l_r_l_l : tree_5_3_12_r_l_r_l_l.check (Cache.guardStep 5 3 3 2 tree_5_3_13) = true := by
  decide +kernel

theorem good_tree_5_3_12_r_l_r_l_r : tree_5_3_12_r_l_r_l_r.check (Cache.guardStep 5 3 3 2 tree_5_3_13) = true := by
  decide +kernel

theorem good_tree_5_3_12_r_l_r_l : tree_5_3_12_r_l_r_l.check (Cache.guardStep 5 3 3 2 tree_5_3_13) = true := by
  exact Cache.check_node (by decide +kernel) good_tree_5_3_12_r_l_r_l_l good_tree_5_3_12_r_l_r_l_r

theorem good_tree_5_3_12_r_l_r_r_l : tree_5_3_12_r_l_r_r_l.check (Cache.guardStep 5 3 3 2 tree_5_3_13) = true := by
  decide +kernel

theorem good_tree_5_3_12_r_l_r_r_r : tree_5_3_12_r_l_r_r_r.check (Cache.guardStep 5 3 3 2 tree_5_3_13) = true := by
  decide +kernel

theorem good_tree_5_3_12_r_l_r_r : tree_5_3_12_r_l_r_r.check (Cache.guardStep 5 3 3 2 tree_5_3_13) = true := by
  exact Cache.check_node (by decide +kernel) good_tree_5_3_12_r_l_r_r_l good_tree_5_3_12_r_l_r_r_r

theorem good_tree_5_3_12_r_l_r : tree_5_3_12_r_l_r.check (Cache.guardStep 5 3 3 2 tree_5_3_13) = true := by
  exact Cache.check_node (by decide +kernel) good_tree_5_3_12_r_l_r_l good_tree_5_3_12_r_l_r_r

theorem good_tree_5_3_12_r_l : tree_5_3_12_r_l.check (Cache.guardStep 5 3 3 2 tree_5_3_13) = true := by
  exact Cache.check_node (by decide +kernel) good_tree_5_3_12_r_l_l good_tree_5_3_12_r_l_r

theorem good_tree_5_3_12_r_r_l_l_l : tree_5_3_12_r_r_l_l_l.check (Cache.guardStep 5 3 3 2 tree_5_3_13) = true := by
  decide +kernel

theorem good_tree_5_3_12_r_r_l_l_r : tree_5_3_12_r_r_l_l_r.check (Cache.guardStep 5 3 3 2 tree_5_3_13) = true := by
  decide +kernel

theorem good_tree_5_3_12_r_r_l_l : tree_5_3_12_r_r_l_l.check (Cache.guardStep 5 3 3 2 tree_5_3_13) = true := by
  exact Cache.check_node (by decide +kernel) good_tree_5_3_12_r_r_l_l_l good_tree_5_3_12_r_r_l_l_r

theorem good_tree_5_3_12_r_r_l_r_l : tree_5_3_12_r_r_l_r_l.check (Cache.guardStep 5 3 3 2 tree_5_3_13) = true := by
  decide +kernel

theorem good_tree_5_3_12_r_r_l_r_r : tree_5_3_12_r_r_l_r_r.check (Cache.guardStep 5 3 3 2 tree_5_3_13) = true := by
  decide +kernel

theorem good_tree_5_3_12_r_r_l_r : tree_5_3_12_r_r_l_r.check (Cache.guardStep 5 3 3 2 tree_5_3_13) = true := by
  exact Cache.check_node (by decide +kernel) good_tree_5_3_12_r_r_l_r_l good_tree_5_3_12_r_r_l_r_r

theorem good_tree_5_3_12_r_r_l : tree_5_3_12_r_r_l.check (Cache.guardStep 5 3 3 2 tree_5_3_13) = true := by
  exact Cache.check_node (by decide +kernel) good_tree_5_3_12_r_r_l_l good_tree_5_3_12_r_r_l_r

theorem good_tree_5_3_12_r_r_r_l_l : tree_5_3_12_r_r_r_l_l.check (Cache.guardStep 5 3 3 2 tree_5_3_13) = true := by
  decide +kernel

theorem good_tree_5_3_12_r_r_r_l_r : tree_5_3_12_r_r_r_l_r.check (Cache.guardStep 5 3 3 2 tree_5_3_13) = true := by
  decide +kernel

theorem good_tree_5_3_12_r_r_r_l : tree_5_3_12_r_r_r_l.check (Cache.guardStep 5 3 3 2 tree_5_3_13) = true := by
  exact Cache.check_node (by decide +kernel) good_tree_5_3_12_r_r_r_l_l good_tree_5_3_12_r_r_r_l_r

theorem good_tree_5_3_12_r_r_r_r_l : tree_5_3_12_r_r_r_r_l.check (Cache.guardStep 5 3 3 2 tree_5_3_13) = true := by
  decide +kernel

theorem good_tree_5_3_12_r_r_r_r_r : tree_5_3_12_r_r_r_r_r.check (Cache.guardStep 5 3 3 2 tree_5_3_13) = true := by
  decide +kernel

theorem good_tree_5_3_12_r_r_r_r : tree_5_3_12_r_r_r_r.check (Cache.guardStep 5 3 3 2 tree_5_3_13) = true := by
  exact Cache.check_node (by decide +kernel) good_tree_5_3_12_r_r_r_r_l good_tree_5_3_12_r_r_r_r_r

theorem good_tree_5_3_12_r_r_r : tree_5_3_12_r_r_r.check (Cache.guardStep 5 3 3 2 tree_5_3_13) = true := by
  exact Cache.check_node (by decide +kernel) good_tree_5_3_12_r_r_r_l good_tree_5_3_12_r_r_r_r

theorem good_tree_5_3_12_r_r : tree_5_3_12_r_r.check (Cache.guardStep 5 3 3 2 tree_5_3_13) = true := by
  exact Cache.check_node (by decide +kernel) good_tree_5_3_12_r_r_l good_tree_5_3_12_r_r_r

theorem good_tree_5_3_12_r : tree_5_3_12_r.check (Cache.guardStep 5 3 3 2 tree_5_3_13) = true := by
  exact Cache.check_node (by decide +kernel) good_tree_5_3_12_r_l good_tree_5_3_12_r_r

theorem good_tree_5_3_12 : tree_5_3_12.check (Cache.guardStep 5 3 3 2 tree_5_3_13) = true := by
  exact Cache.check_node (by decide +kernel) good_tree_5_3_12_l good_tree_5_3_12_r

theorem good_tree_5_3_11_l_l_l_l : tree_5_3_11_l_l_l_l.check (Cache.guardStep 5 3 3 1 tree_5_3_12) = true := by
  decide +kernel

theorem good_tree_5_3_11_l_l_l_r : tree_5_3_11_l_l_l_r.check (Cache.guardStep 5 3 3 1 tree_5_3_12) = true := by
  decide +kernel

theorem good_tree_5_3_11_l_l_l : tree_5_3_11_l_l_l.check (Cache.guardStep 5 3 3 1 tree_5_3_12) = true := by
  exact Cache.check_node (by decide +kernel) good_tree_5_3_11_l_l_l_l good_tree_5_3_11_l_l_l_r

theorem good_tree_5_3_11_l_l_r_l : tree_5_3_11_l_l_r_l.check (Cache.guardStep 5 3 3 1 tree_5_3_12) = true := by
  decide +kernel

theorem good_tree_5_3_11_l_l_r_r : tree_5_3_11_l_l_r_r.check (Cache.guardStep 5 3 3 1 tree_5_3_12) = true := by
  decide +kernel

theorem good_tree_5_3_11_l_l_r : tree_5_3_11_l_l_r.check (Cache.guardStep 5 3 3 1 tree_5_3_12) = true := by
  exact Cache.check_node (by decide +kernel) good_tree_5_3_11_l_l_r_l good_tree_5_3_11_l_l_r_r

theorem good_tree_5_3_11_l_l : tree_5_3_11_l_l.check (Cache.guardStep 5 3 3 1 tree_5_3_12) = true := by
  exact Cache.check_node (by decide +kernel) good_tree_5_3_11_l_l_l good_tree_5_3_11_l_l_r

theorem good_tree_5_3_11_l_r_l_l : tree_5_3_11_l_r_l_l.check (Cache.guardStep 5 3 3 1 tree_5_3_12) = true := by
  decide +kernel

theorem good_tree_5_3_11_l_r_l_r : tree_5_3_11_l_r_l_r.check (Cache.guardStep 5 3 3 1 tree_5_3_12) = true := by
  decide +kernel

theorem good_tree_5_3_11_l_r_l : tree_5_3_11_l_r_l.check (Cache.guardStep 5 3 3 1 tree_5_3_12) = true := by
  exact Cache.check_node (by decide +kernel) good_tree_5_3_11_l_r_l_l good_tree_5_3_11_l_r_l_r

theorem good_tree_5_3_11_l_r_r_l : tree_5_3_11_l_r_r_l.check (Cache.guardStep 5 3 3 1 tree_5_3_12) = true := by
  decide +kernel

theorem good_tree_5_3_11_l_r_r_r : tree_5_3_11_l_r_r_r.check (Cache.guardStep 5 3 3 1 tree_5_3_12) = true := by
  decide +kernel

theorem good_tree_5_3_11_l_r_r : tree_5_3_11_l_r_r.check (Cache.guardStep 5 3 3 1 tree_5_3_12) = true := by
  exact Cache.check_node (by decide +kernel) good_tree_5_3_11_l_r_r_l good_tree_5_3_11_l_r_r_r

theorem good_tree_5_3_11_l_r : tree_5_3_11_l_r.check (Cache.guardStep 5 3 3 1 tree_5_3_12) = true := by
  exact Cache.check_node (by decide +kernel) good_tree_5_3_11_l_r_l good_tree_5_3_11_l_r_r

theorem good_tree_5_3_11_l : tree_5_3_11_l.check (Cache.guardStep 5 3 3 1 tree_5_3_12) = true := by
  exact Cache.check_node (by decide +kernel) good_tree_5_3_11_l_l good_tree_5_3_11_l_r

theorem good_tree_5_3_11_r_l_l_l : tree_5_3_11_r_l_l_l.check (Cache.guardStep 5 3 3 1 tree_5_3_12) = true := by
  decide +kernel

theorem good_tree_5_3_11_r_l_l_r : tree_5_3_11_r_l_l_r.check (Cache.guardStep 5 3 3 1 tree_5_3_12) = true := by
  decide +kernel

theorem good_tree_5_3_11_r_l_l : tree_5_3_11_r_l_l.check (Cache.guardStep 5 3 3 1 tree_5_3_12) = true := by
  exact Cache.check_node (by decide +kernel) good_tree_5_3_11_r_l_l_l good_tree_5_3_11_r_l_l_r

theorem good_tree_5_3_11_r_l_r_l : tree_5_3_11_r_l_r_l.check (Cache.guardStep 5 3 3 1 tree_5_3_12) = true := by
  decide +kernel

theorem good_tree_5_3_11_r_l_r_r : tree_5_3_11_r_l_r_r.check (Cache.guardStep 5 3 3 1 tree_5_3_12) = true := by
  decide +kernel

theorem good_tree_5_3_11_r_l_r : tree_5_3_11_r_l_r.check (Cache.guardStep 5 3 3 1 tree_5_3_12) = true := by
  exact Cache.check_node (by decide +kernel) good_tree_5_3_11_r_l_r_l good_tree_5_3_11_r_l_r_r

theorem good_tree_5_3_11_r_l : tree_5_3_11_r_l.check (Cache.guardStep 5 3 3 1 tree_5_3_12) = true := by
  exact Cache.check_node (by decide +kernel) good_tree_5_3_11_r_l_l good_tree_5_3_11_r_l_r

theorem good_tree_5_3_11_r_r_l_l : tree_5_3_11_r_r_l_l.check (Cache.guardStep 5 3 3 1 tree_5_3_12) = true := by
  decide +kernel

theorem good_tree_5_3_11_r_r_l_r : tree_5_3_11_r_r_l_r.check (Cache.guardStep 5 3 3 1 tree_5_3_12) = true := by
  decide +kernel

theorem good_tree_5_3_11_r_r_l : tree_5_3_11_r_r_l.check (Cache.guardStep 5 3 3 1 tree_5_3_12) = true := by
  exact Cache.check_node (by decide +kernel) good_tree_5_3_11_r_r_l_l good_tree_5_3_11_r_r_l_r

theorem good_tree_5_3_11_r_r_r_l : tree_5_3_11_r_r_r_l.check (Cache.guardStep 5 3 3 1 tree_5_3_12) = true := by
  decide +kernel

theorem good_tree_5_3_11_r_r_r_r : tree_5_3_11_r_r_r_r.check (Cache.guardStep 5 3 3 1 tree_5_3_12) = true := by
  decide +kernel

theorem good_tree_5_3_11_r_r_r : tree_5_3_11_r_r_r.check (Cache.guardStep 5 3 3 1 tree_5_3_12) = true := by
  exact Cache.check_node (by decide +kernel) good_tree_5_3_11_r_r_r_l good_tree_5_3_11_r_r_r_r

theorem good_tree_5_3_11_r_r : tree_5_3_11_r_r.check (Cache.guardStep 5 3 3 1 tree_5_3_12) = true := by
  exact Cache.check_node (by decide +kernel) good_tree_5_3_11_r_r_l good_tree_5_3_11_r_r_r

theorem good_tree_5_3_11_r : tree_5_3_11_r.check (Cache.guardStep 5 3 3 1 tree_5_3_12) = true := by
  exact Cache.check_node (by decide +kernel) good_tree_5_3_11_r_l good_tree_5_3_11_r_r

theorem good_tree_5_3_11 : tree_5_3_11.check (Cache.guardStep 5 3 3 1 tree_5_3_12) = true := by
  exact Cache.check_node (by decide +kernel) good_tree_5_3_11_l good_tree_5_3_11_r

theorem good_tree_5_3_10_l_l_l_l : tree_5_3_10_l_l_l_l.check (Cache.guardStep 5 3 3 0 tree_5_3_11) = true := by
  decide +kernel

theorem good_tree_5_3_10_l_l_l_r : tree_5_3_10_l_l_l_r.check (Cache.guardStep 5 3 3 0 tree_5_3_11) = true := by
  decide +kernel

theorem good_tree_5_3_10_l_l_l : tree_5_3_10_l_l_l.check (Cache.guardStep 5 3 3 0 tree_5_3_11) = true := by
  exact Cache.check_node (by decide +kernel) good_tree_5_3_10_l_l_l_l good_tree_5_3_10_l_l_l_r

theorem good_tree_5_3_10_l_l_r_l : tree_5_3_10_l_l_r_l.check (Cache.guardStep 5 3 3 0 tree_5_3_11) = true := by
  decide +kernel

theorem good_tree_5_3_10_l_l_r_r : tree_5_3_10_l_l_r_r.check (Cache.guardStep 5 3 3 0 tree_5_3_11) = true := by
  decide +kernel

theorem good_tree_5_3_10_l_l_r : tree_5_3_10_l_l_r.check (Cache.guardStep 5 3 3 0 tree_5_3_11) = true := by
  exact Cache.check_node (by decide +kernel) good_tree_5_3_10_l_l_r_l good_tree_5_3_10_l_l_r_r

theorem good_tree_5_3_10_l_l : tree_5_3_10_l_l.check (Cache.guardStep 5 3 3 0 tree_5_3_11) = true := by
  exact Cache.check_node (by decide +kernel) good_tree_5_3_10_l_l_l good_tree_5_3_10_l_l_r

theorem good_tree_5_3_10_l_r_l_l : tree_5_3_10_l_r_l_l.check (Cache.guardStep 5 3 3 0 tree_5_3_11) = true := by
  decide +kernel

theorem good_tree_5_3_10_l_r_l_r : tree_5_3_10_l_r_l_r.check (Cache.guardStep 5 3 3 0 tree_5_3_11) = true := by
  decide +kernel

theorem good_tree_5_3_10_l_r_l : tree_5_3_10_l_r_l.check (Cache.guardStep 5 3 3 0 tree_5_3_11) = true := by
  exact Cache.check_node (by decide +kernel) good_tree_5_3_10_l_r_l_l good_tree_5_3_10_l_r_l_r

theorem good_tree_5_3_10_l_r_r_l : tree_5_3_10_l_r_r_l.check (Cache.guardStep 5 3 3 0 tree_5_3_11) = true := by
  decide +kernel

theorem good_tree_5_3_10_l_r_r_r : tree_5_3_10_l_r_r_r.check (Cache.guardStep 5 3 3 0 tree_5_3_11) = true := by
  decide +kernel

theorem good_tree_5_3_10_l_r_r : tree_5_3_10_l_r_r.check (Cache.guardStep 5 3 3 0 tree_5_3_11) = true := by
  exact Cache.check_node (by decide +kernel) good_tree_5_3_10_l_r_r_l good_tree_5_3_10_l_r_r_r

theorem good_tree_5_3_10_l_r : tree_5_3_10_l_r.check (Cache.guardStep 5 3 3 0 tree_5_3_11) = true := by
  exact Cache.check_node (by decide +kernel) good_tree_5_3_10_l_r_l good_tree_5_3_10_l_r_r

theorem good_tree_5_3_10_l : tree_5_3_10_l.check (Cache.guardStep 5 3 3 0 tree_5_3_11) = true := by
  exact Cache.check_node (by decide +kernel) good_tree_5_3_10_l_l good_tree_5_3_10_l_r

theorem good_tree_5_3_10_r_l_l_l : tree_5_3_10_r_l_l_l.check (Cache.guardStep 5 3 3 0 tree_5_3_11) = true := by
  decide +kernel

theorem good_tree_5_3_10_r_l_l_r : tree_5_3_10_r_l_l_r.check (Cache.guardStep 5 3 3 0 tree_5_3_11) = true := by
  decide +kernel

theorem good_tree_5_3_10_r_l_l : tree_5_3_10_r_l_l.check (Cache.guardStep 5 3 3 0 tree_5_3_11) = true := by
  exact Cache.check_node (by decide +kernel) good_tree_5_3_10_r_l_l_l good_tree_5_3_10_r_l_l_r

theorem good_tree_5_3_10_r_l_r_l : tree_5_3_10_r_l_r_l.check (Cache.guardStep 5 3 3 0 tree_5_3_11) = true := by
  decide +kernel

theorem good_tree_5_3_10_r_l_r_r : tree_5_3_10_r_l_r_r.check (Cache.guardStep 5 3 3 0 tree_5_3_11) = true := by
  decide +kernel

theorem good_tree_5_3_10_r_l_r : tree_5_3_10_r_l_r.check (Cache.guardStep 5 3 3 0 tree_5_3_11) = true := by
  exact Cache.check_node (by decide +kernel) good_tree_5_3_10_r_l_r_l good_tree_5_3_10_r_l_r_r

theorem good_tree_5_3_10_r_l : tree_5_3_10_r_l.check (Cache.guardStep 5 3 3 0 tree_5_3_11) = true := by
  exact Cache.check_node (by decide +kernel) good_tree_5_3_10_r_l_l good_tree_5_3_10_r_l_r

theorem good_tree_5_3_10_r_r_l_l : tree_5_3_10_r_r_l_l.check (Cache.guardStep 5 3 3 0 tree_5_3_11) = true := by
  decide +kernel

theorem good_tree_5_3_10_r_r_l_r : tree_5_3_10_r_r_l_r.check (Cache.guardStep 5 3 3 0 tree_5_3_11) = true := by
  decide +kernel

theorem good_tree_5_3_10_r_r_l : tree_5_3_10_r_r_l.check (Cache.guardStep 5 3 3 0 tree_5_3_11) = true := by
  exact Cache.check_node (by decide +kernel) good_tree_5_3_10_r_r_l_l good_tree_5_3_10_r_r_l_r

theorem good_tree_5_3_10_r_r_r_l : tree_5_3_10_r_r_r_l.check (Cache.guardStep 5 3 3 0 tree_5_3_11) = true := by
  decide +kernel

theorem good_tree_5_3_10_r_r_r_r : tree_5_3_10_r_r_r_r.check (Cache.guardStep 5 3 3 0 tree_5_3_11) = true := by
  decide +kernel

theorem good_tree_5_3_10_r_r_r : tree_5_3_10_r_r_r.check (Cache.guardStep 5 3 3 0 tree_5_3_11) = true := by
  exact Cache.check_node (by decide +kernel) good_tree_5_3_10_r_r_r_l good_tree_5_3_10_r_r_r_r

theorem good_tree_5_3_10_r_r : tree_5_3_10_r_r.check (Cache.guardStep 5 3 3 0 tree_5_3_11) = true := by
  exact Cache.check_node (by decide +kernel) good_tree_5_3_10_r_r_l good_tree_5_3_10_r_r_r

theorem good_tree_5_3_10_r : tree_5_3_10_r.check (Cache.guardStep 5 3 3 0 tree_5_3_11) = true := by
  exact Cache.check_node (by decide +kernel) good_tree_5_3_10_r_l good_tree_5_3_10_r_r

theorem good_tree_5_3_10 : tree_5_3_10.check (Cache.guardStep 5 3 3 0 tree_5_3_11) = true := by
  exact Cache.check_node (by decide +kernel) good_tree_5_3_10_l good_tree_5_3_10_r

theorem good_tree_5_3_9_l_l_l_l : tree_5_3_9_l_l_l_l.check (Cache.guardStep 5 3 2 4 tree_5_3_10) = true := by
  decide +kernel

theorem good_tree_5_3_9_l_l_l_r : tree_5_3_9_l_l_l_r.check (Cache.guardStep 5 3 2 4 tree_5_3_10) = true := by
  decide +kernel

theorem good_tree_5_3_9_l_l_l : tree_5_3_9_l_l_l.check (Cache.guardStep 5 3 2 4 tree_5_3_10) = true := by
  exact Cache.check_node (by decide +kernel) good_tree_5_3_9_l_l_l_l good_tree_5_3_9_l_l_l_r

theorem good_tree_5_3_9_l_l_r_l : tree_5_3_9_l_l_r_l.check (Cache.guardStep 5 3 2 4 tree_5_3_10) = true := by
  decide +kernel

theorem good_tree_5_3_9_l_l_r_r : tree_5_3_9_l_l_r_r.check (Cache.guardStep 5 3 2 4 tree_5_3_10) = true := by
  decide +kernel

theorem good_tree_5_3_9_l_l_r : tree_5_3_9_l_l_r.check (Cache.guardStep 5 3 2 4 tree_5_3_10) = true := by
  exact Cache.check_node (by decide +kernel) good_tree_5_3_9_l_l_r_l good_tree_5_3_9_l_l_r_r

theorem good_tree_5_3_9_l_l : tree_5_3_9_l_l.check (Cache.guardStep 5 3 2 4 tree_5_3_10) = true := by
  exact Cache.check_node (by decide +kernel) good_tree_5_3_9_l_l_l good_tree_5_3_9_l_l_r

theorem good_tree_5_3_9_l_r_l_l : tree_5_3_9_l_r_l_l.check (Cache.guardStep 5 3 2 4 tree_5_3_10) = true := by
  decide +kernel

theorem good_tree_5_3_9_l_r_l_r : tree_5_3_9_l_r_l_r.check (Cache.guardStep 5 3 2 4 tree_5_3_10) = true := by
  decide +kernel

theorem good_tree_5_3_9_l_r_l : tree_5_3_9_l_r_l.check (Cache.guardStep 5 3 2 4 tree_5_3_10) = true := by
  exact Cache.check_node (by decide +kernel) good_tree_5_3_9_l_r_l_l good_tree_5_3_9_l_r_l_r

theorem good_tree_5_3_9_l_r_r_l : tree_5_3_9_l_r_r_l.check (Cache.guardStep 5 3 2 4 tree_5_3_10) = true := by
  decide +kernel

theorem good_tree_5_3_9_l_r_r_r : tree_5_3_9_l_r_r_r.check (Cache.guardStep 5 3 2 4 tree_5_3_10) = true := by
  decide +kernel

theorem good_tree_5_3_9_l_r_r : tree_5_3_9_l_r_r.check (Cache.guardStep 5 3 2 4 tree_5_3_10) = true := by
  exact Cache.check_node (by decide +kernel) good_tree_5_3_9_l_r_r_l good_tree_5_3_9_l_r_r_r

theorem good_tree_5_3_9_l_r : tree_5_3_9_l_r.check (Cache.guardStep 5 3 2 4 tree_5_3_10) = true := by
  exact Cache.check_node (by decide +kernel) good_tree_5_3_9_l_r_l good_tree_5_3_9_l_r_r

theorem good_tree_5_3_9_l : tree_5_3_9_l.check (Cache.guardStep 5 3 2 4 tree_5_3_10) = true := by
  exact Cache.check_node (by decide +kernel) good_tree_5_3_9_l_l good_tree_5_3_9_l_r

theorem good_tree_5_3_9_r_l_l_l : tree_5_3_9_r_l_l_l.check (Cache.guardStep 5 3 2 4 tree_5_3_10) = true := by
  decide +kernel

theorem good_tree_5_3_9_r_l_l_r : tree_5_3_9_r_l_l_r.check (Cache.guardStep 5 3 2 4 tree_5_3_10) = true := by
  decide +kernel

theorem good_tree_5_3_9_r_l_l : tree_5_3_9_r_l_l.check (Cache.guardStep 5 3 2 4 tree_5_3_10) = true := by
  exact Cache.check_node (by decide +kernel) good_tree_5_3_9_r_l_l_l good_tree_5_3_9_r_l_l_r

theorem good_tree_5_3_9_r_l_r_l : tree_5_3_9_r_l_r_l.check (Cache.guardStep 5 3 2 4 tree_5_3_10) = true := by
  decide +kernel

theorem good_tree_5_3_9_r_l_r_r : tree_5_3_9_r_l_r_r.check (Cache.guardStep 5 3 2 4 tree_5_3_10) = true := by
  decide +kernel

theorem good_tree_5_3_9_r_l_r : tree_5_3_9_r_l_r.check (Cache.guardStep 5 3 2 4 tree_5_3_10) = true := by
  exact Cache.check_node (by decide +kernel) good_tree_5_3_9_r_l_r_l good_tree_5_3_9_r_l_r_r

theorem good_tree_5_3_9_r_l : tree_5_3_9_r_l.check (Cache.guardStep 5 3 2 4 tree_5_3_10) = true := by
  exact Cache.check_node (by decide +kernel) good_tree_5_3_9_r_l_l good_tree_5_3_9_r_l_r

theorem good_tree_5_3_9_r_r_l_l : tree_5_3_9_r_r_l_l.check (Cache.guardStep 5 3 2 4 tree_5_3_10) = true := by
  decide +kernel

theorem good_tree_5_3_9_r_r_l_r : tree_5_3_9_r_r_l_r.check (Cache.guardStep 5 3 2 4 tree_5_3_10) = true := by
  decide +kernel

theorem good_tree_5_3_9_r_r_l : tree_5_3_9_r_r_l.check (Cache.guardStep 5 3 2 4 tree_5_3_10) = true := by
  exact Cache.check_node (by decide +kernel) good_tree_5_3_9_r_r_l_l good_tree_5_3_9_r_r_l_r

theorem good_tree_5_3_9_r_r_r_l : tree_5_3_9_r_r_r_l.check (Cache.guardStep 5 3 2 4 tree_5_3_10) = true := by
  decide +kernel

theorem good_tree_5_3_9_r_r_r_r : tree_5_3_9_r_r_r_r.check (Cache.guardStep 5 3 2 4 tree_5_3_10) = true := by
  decide +kernel

theorem good_tree_5_3_9_r_r_r : tree_5_3_9_r_r_r.check (Cache.guardStep 5 3 2 4 tree_5_3_10) = true := by
  exact Cache.check_node (by decide +kernel) good_tree_5_3_9_r_r_r_l good_tree_5_3_9_r_r_r_r

theorem good_tree_5_3_9_r_r : tree_5_3_9_r_r.check (Cache.guardStep 5 3 2 4 tree_5_3_10) = true := by
  exact Cache.check_node (by decide +kernel) good_tree_5_3_9_r_r_l good_tree_5_3_9_r_r_r

theorem good_tree_5_3_9_r : tree_5_3_9_r.check (Cache.guardStep 5 3 2 4 tree_5_3_10) = true := by
  exact Cache.check_node (by decide +kernel) good_tree_5_3_9_r_l good_tree_5_3_9_r_r

theorem good_tree_5_3_9 : tree_5_3_9.check (Cache.guardStep 5 3 2 4 tree_5_3_10) = true := by
  exact Cache.check_node (by decide +kernel) good_tree_5_3_9_l good_tree_5_3_9_r

theorem good_tree_5_3_8_l_l_l : tree_5_3_8_l_l_l.check (Cache.guardStep 5 3 2 3 tree_5_3_9) = true := by
  decide +kernel

theorem good_tree_5_3_8_l_l_r : tree_5_3_8_l_l_r.check (Cache.guardStep 5 3 2 3 tree_5_3_9) = true := by
  decide +kernel

theorem good_tree_5_3_8_l_l : tree_5_3_8_l_l.check (Cache.guardStep 5 3 2 3 tree_5_3_9) = true := by
  exact Cache.check_node (by decide +kernel) good_tree_5_3_8_l_l_l good_tree_5_3_8_l_l_r

theorem good_tree_5_3_8_l_r_l : tree_5_3_8_l_r_l.check (Cache.guardStep 5 3 2 3 tree_5_3_9) = true := by
  decide +kernel

theorem good_tree_5_3_8_l_r_r : tree_5_3_8_l_r_r.check (Cache.guardStep 5 3 2 3 tree_5_3_9) = true := by
  decide +kernel

theorem good_tree_5_3_8_l_r : tree_5_3_8_l_r.check (Cache.guardStep 5 3 2 3 tree_5_3_9) = true := by
  exact Cache.check_node (by decide +kernel) good_tree_5_3_8_l_r_l good_tree_5_3_8_l_r_r

theorem good_tree_5_3_8_l : tree_5_3_8_l.check (Cache.guardStep 5 3 2 3 tree_5_3_9) = true := by
  exact Cache.check_node (by decide +kernel) good_tree_5_3_8_l_l good_tree_5_3_8_l_r

theorem good_tree_5_3_8_r_l_l : tree_5_3_8_r_l_l.check (Cache.guardStep 5 3 2 3 tree_5_3_9) = true := by
  decide +kernel

theorem good_tree_5_3_8_r_l_r : tree_5_3_8_r_l_r.check (Cache.guardStep 5 3 2 3 tree_5_3_9) = true := by
  decide +kernel

theorem good_tree_5_3_8_r_l : tree_5_3_8_r_l.check (Cache.guardStep 5 3 2 3 tree_5_3_9) = true := by
  exact Cache.check_node (by decide +kernel) good_tree_5_3_8_r_l_l good_tree_5_3_8_r_l_r

theorem good_tree_5_3_8_r_r_l : tree_5_3_8_r_r_l.check (Cache.guardStep 5 3 2 3 tree_5_3_9) = true := by
  decide +kernel

theorem good_tree_5_3_8_r_r_r : tree_5_3_8_r_r_r.check (Cache.guardStep 5 3 2 3 tree_5_3_9) = true := by
  decide +kernel

theorem good_tree_5_3_8_r_r : tree_5_3_8_r_r.check (Cache.guardStep 5 3 2 3 tree_5_3_9) = true := by
  exact Cache.check_node (by decide +kernel) good_tree_5_3_8_r_r_l good_tree_5_3_8_r_r_r

theorem good_tree_5_3_8_r : tree_5_3_8_r.check (Cache.guardStep 5 3 2 3 tree_5_3_9) = true := by
  exact Cache.check_node (by decide +kernel) good_tree_5_3_8_r_l good_tree_5_3_8_r_r

theorem good_tree_5_3_8 : tree_5_3_8.check (Cache.guardStep 5 3 2 3 tree_5_3_9) = true := by
  exact Cache.check_node (by decide +kernel) good_tree_5_3_8_l good_tree_5_3_8_r

theorem good_tree_5_3_7_l_l_l : tree_5_3_7_l_l_l.check (Cache.guardStep 5 3 2 2 tree_5_3_8) = true := by
  decide +kernel

theorem good_tree_5_3_7_l_l_r : tree_5_3_7_l_l_r.check (Cache.guardStep 5 3 2 2 tree_5_3_8) = true := by
  decide +kernel

theorem good_tree_5_3_7_l_l : tree_5_3_7_l_l.check (Cache.guardStep 5 3 2 2 tree_5_3_8) = true := by
  exact Cache.check_node (by decide +kernel) good_tree_5_3_7_l_l_l good_tree_5_3_7_l_l_r

theorem good_tree_5_3_7_l_r_l : tree_5_3_7_l_r_l.check (Cache.guardStep 5 3 2 2 tree_5_3_8) = true := by
  decide +kernel

theorem good_tree_5_3_7_l_r_r : tree_5_3_7_l_r_r.check (Cache.guardStep 5 3 2 2 tree_5_3_8) = true := by
  decide +kernel

theorem good_tree_5_3_7_l_r : tree_5_3_7_l_r.check (Cache.guardStep 5 3 2 2 tree_5_3_8) = true := by
  exact Cache.check_node (by decide +kernel) good_tree_5_3_7_l_r_l good_tree_5_3_7_l_r_r

theorem good_tree_5_3_7_l : tree_5_3_7_l.check (Cache.guardStep 5 3 2 2 tree_5_3_8) = true := by
  exact Cache.check_node (by decide +kernel) good_tree_5_3_7_l_l good_tree_5_3_7_l_r

theorem good_tree_5_3_7_r_l_l : tree_5_3_7_r_l_l.check (Cache.guardStep 5 3 2 2 tree_5_3_8) = true := by
  decide +kernel

theorem good_tree_5_3_7_r_l_r : tree_5_3_7_r_l_r.check (Cache.guardStep 5 3 2 2 tree_5_3_8) = true := by
  decide +kernel

theorem good_tree_5_3_7_r_l : tree_5_3_7_r_l.check (Cache.guardStep 5 3 2 2 tree_5_3_8) = true := by
  exact Cache.check_node (by decide +kernel) good_tree_5_3_7_r_l_l good_tree_5_3_7_r_l_r

theorem good_tree_5_3_7_r_r_l : tree_5_3_7_r_r_l.check (Cache.guardStep 5 3 2 2 tree_5_3_8) = true := by
  decide +kernel

theorem good_tree_5_3_7_r_r_r : tree_5_3_7_r_r_r.check (Cache.guardStep 5 3 2 2 tree_5_3_8) = true := by
  decide +kernel

theorem good_tree_5_3_7_r_r : tree_5_3_7_r_r.check (Cache.guardStep 5 3 2 2 tree_5_3_8) = true := by
  exact Cache.check_node (by decide +kernel) good_tree_5_3_7_r_r_l good_tree_5_3_7_r_r_r

theorem good_tree_5_3_7_r : tree_5_3_7_r.check (Cache.guardStep 5 3 2 2 tree_5_3_8) = true := by
  exact Cache.check_node (by decide +kernel) good_tree_5_3_7_r_l good_tree_5_3_7_r_r

theorem good_tree_5_3_7 : tree_5_3_7.check (Cache.guardStep 5 3 2 2 tree_5_3_8) = true := by
  exact Cache.check_node (by decide +kernel) good_tree_5_3_7_l good_tree_5_3_7_r

theorem good_tree_5_3_6_l_l_l : tree_5_3_6_l_l_l.check (Cache.guardStep 5 3 2 1 tree_5_3_7) = true := by
  decide +kernel

theorem good_tree_5_3_6_l_l_r : tree_5_3_6_l_l_r.check (Cache.guardStep 5 3 2 1 tree_5_3_7) = true := by
  decide +kernel

theorem good_tree_5_3_6_l_l : tree_5_3_6_l_l.check (Cache.guardStep 5 3 2 1 tree_5_3_7) = true := by
  exact Cache.check_node (by decide +kernel) good_tree_5_3_6_l_l_l good_tree_5_3_6_l_l_r

theorem good_tree_5_3_6_l_r_l : tree_5_3_6_l_r_l.check (Cache.guardStep 5 3 2 1 tree_5_3_7) = true := by
  decide +kernel

theorem good_tree_5_3_6_l_r_r : tree_5_3_6_l_r_r.check (Cache.guardStep 5 3 2 1 tree_5_3_7) = true := by
  decide +kernel

theorem good_tree_5_3_6_l_r : tree_5_3_6_l_r.check (Cache.guardStep 5 3 2 1 tree_5_3_7) = true := by
  exact Cache.check_node (by decide +kernel) good_tree_5_3_6_l_r_l good_tree_5_3_6_l_r_r

theorem good_tree_5_3_6_l : tree_5_3_6_l.check (Cache.guardStep 5 3 2 1 tree_5_3_7) = true := by
  exact Cache.check_node (by decide +kernel) good_tree_5_3_6_l_l good_tree_5_3_6_l_r

theorem good_tree_5_3_6_r_l_l : tree_5_3_6_r_l_l.check (Cache.guardStep 5 3 2 1 tree_5_3_7) = true := by
  decide +kernel

theorem good_tree_5_3_6_r_l_r : tree_5_3_6_r_l_r.check (Cache.guardStep 5 3 2 1 tree_5_3_7) = true := by
  decide +kernel

theorem good_tree_5_3_6_r_l : tree_5_3_6_r_l.check (Cache.guardStep 5 3 2 1 tree_5_3_7) = true := by
  exact Cache.check_node (by decide +kernel) good_tree_5_3_6_r_l_l good_tree_5_3_6_r_l_r

theorem good_tree_5_3_6_r_r_l : tree_5_3_6_r_r_l.check (Cache.guardStep 5 3 2 1 tree_5_3_7) = true := by
  decide +kernel

theorem good_tree_5_3_6_r_r_r : tree_5_3_6_r_r_r.check (Cache.guardStep 5 3 2 1 tree_5_3_7) = true := by
  decide +kernel

theorem good_tree_5_3_6_r_r : tree_5_3_6_r_r.check (Cache.guardStep 5 3 2 1 tree_5_3_7) = true := by
  exact Cache.check_node (by decide +kernel) good_tree_5_3_6_r_r_l good_tree_5_3_6_r_r_r

theorem good_tree_5_3_6_r : tree_5_3_6_r.check (Cache.guardStep 5 3 2 1 tree_5_3_7) = true := by
  exact Cache.check_node (by decide +kernel) good_tree_5_3_6_r_l good_tree_5_3_6_r_r

theorem good_tree_5_3_6 : tree_5_3_6.check (Cache.guardStep 5 3 2 1 tree_5_3_7) = true := by
  exact Cache.check_node (by decide +kernel) good_tree_5_3_6_l good_tree_5_3_6_r

theorem good_tree_5_3_5_l_l : tree_5_3_5_l_l.check (Cache.guardStep 5 3 2 0 tree_5_3_6) = true := by
  decide +kernel

theorem good_tree_5_3_5_l_r : tree_5_3_5_l_r.check (Cache.guardStep 5 3 2 0 tree_5_3_6) = true := by
  decide +kernel

theorem good_tree_5_3_5_l : tree_5_3_5_l.check (Cache.guardStep 5 3 2 0 tree_5_3_6) = true := by
  exact Cache.check_node (by decide +kernel) good_tree_5_3_5_l_l good_tree_5_3_5_l_r

theorem good_tree_5_3_5_r_l : tree_5_3_5_r_l.check (Cache.guardStep 5 3 2 0 tree_5_3_6) = true := by
  decide +kernel

theorem good_tree_5_3_5_r_r : tree_5_3_5_r_r.check (Cache.guardStep 5 3 2 0 tree_5_3_6) = true := by
  decide +kernel

theorem good_tree_5_3_5_r : tree_5_3_5_r.check (Cache.guardStep 5 3 2 0 tree_5_3_6) = true := by
  exact Cache.check_node (by decide +kernel) good_tree_5_3_5_r_l good_tree_5_3_5_r_r

theorem good_tree_5_3_5 : tree_5_3_5.check (Cache.guardStep 5 3 2 0 tree_5_3_6) = true := by
  exact Cache.check_node (by decide +kernel) good_tree_5_3_5_l good_tree_5_3_5_r

theorem good_tree_5_3_4_l : tree_5_3_4_l.check (Cache.guardStep 5 3 1 4 tree_5_3_5) = true := by
  decide +kernel

theorem good_tree_5_3_4_r : tree_5_3_4_r.check (Cache.guardStep 5 3 1 4 tree_5_3_5) = true := by
  decide +kernel

theorem good_tree_5_3_4 : tree_5_3_4.check (Cache.guardStep 5 3 1 4 tree_5_3_5) = true := by
  exact Cache.check_node (by decide +kernel) good_tree_5_3_4_l good_tree_5_3_4_r

theorem good_tree_5_3_3 : tree_5_3_3.check (Cache.guardStep 5 3 1 3 tree_5_3_4) = true := by
  decide +kernel

theorem good_tree_5_3_2 : tree_5_3_2.check (Cache.guardStep 5 3 1 2 tree_5_3_3) = true := by
  decide +kernel

theorem good_tree_5_3_1 : tree_5_3_1.check (Cache.guardStep 5 3 1 1 tree_5_3_2) = true := by
  decide +kernel

theorem good_tree_5_3_0 : tree_5_3_0.check (Cache.guardStep 5 3 1 0 tree_5_3_1) = true := by
  decide +kernel

end A002956.Transfer
