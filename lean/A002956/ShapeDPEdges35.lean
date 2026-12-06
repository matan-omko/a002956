import A002956.ShapeDP35
import A002956.LargePairLedgerBits
import A002956.ProfileRowTable
import A002956.CoefficientBits

namespace A002956.Transfer

set_option Elab.async false
set_option maxHeartbeats 20000000
set_option maxRecDepth 16384

theorem good_tree_3_5_14_l_l_l_l_l_l : tree_3_5_14_l_l_l_l_l_l.check (Cache.guardStep 3 5 5 2 tree_3_5_15) = true := by
  decide +kernel

theorem good_tree_3_5_14_l_l_l_l_l_r : tree_3_5_14_l_l_l_l_l_r.check (Cache.guardStep 3 5 5 2 tree_3_5_15) = true := by
  decide +kernel

theorem good_tree_3_5_14_l_l_l_l_l : tree_3_5_14_l_l_l_l_l.check (Cache.guardStep 3 5 5 2 tree_3_5_15) = true := by
  exact Cache.check_node (by decide +kernel) good_tree_3_5_14_l_l_l_l_l_l good_tree_3_5_14_l_l_l_l_l_r

theorem good_tree_3_5_14_l_l_l_l_r_l : tree_3_5_14_l_l_l_l_r_l.check (Cache.guardStep 3 5 5 2 tree_3_5_15) = true := by
  decide +kernel

theorem good_tree_3_5_14_l_l_l_l_r_r : tree_3_5_14_l_l_l_l_r_r.check (Cache.guardStep 3 5 5 2 tree_3_5_15) = true := by
  decide +kernel

theorem good_tree_3_5_14_l_l_l_l_r : tree_3_5_14_l_l_l_l_r.check (Cache.guardStep 3 5 5 2 tree_3_5_15) = true := by
  exact Cache.check_node (by decide +kernel) good_tree_3_5_14_l_l_l_l_r_l good_tree_3_5_14_l_l_l_l_r_r

theorem good_tree_3_5_14_l_l_l_l : tree_3_5_14_l_l_l_l.check (Cache.guardStep 3 5 5 2 tree_3_5_15) = true := by
  exact Cache.check_node (by decide +kernel) good_tree_3_5_14_l_l_l_l_l good_tree_3_5_14_l_l_l_l_r

theorem good_tree_3_5_14_l_l_l_r_l_l : tree_3_5_14_l_l_l_r_l_l.check (Cache.guardStep 3 5 5 2 tree_3_5_15) = true := by
  decide +kernel

theorem good_tree_3_5_14_l_l_l_r_l_r : tree_3_5_14_l_l_l_r_l_r.check (Cache.guardStep 3 5 5 2 tree_3_5_15) = true := by
  decide +kernel

theorem good_tree_3_5_14_l_l_l_r_l : tree_3_5_14_l_l_l_r_l.check (Cache.guardStep 3 5 5 2 tree_3_5_15) = true := by
  exact Cache.check_node (by decide +kernel) good_tree_3_5_14_l_l_l_r_l_l good_tree_3_5_14_l_l_l_r_l_r

theorem good_tree_3_5_14_l_l_l_r_r_l : tree_3_5_14_l_l_l_r_r_l.check (Cache.guardStep 3 5 5 2 tree_3_5_15) = true := by
  decide +kernel

theorem good_tree_3_5_14_l_l_l_r_r_r : tree_3_5_14_l_l_l_r_r_r.check (Cache.guardStep 3 5 5 2 tree_3_5_15) = true := by
  decide +kernel

theorem good_tree_3_5_14_l_l_l_r_r : tree_3_5_14_l_l_l_r_r.check (Cache.guardStep 3 5 5 2 tree_3_5_15) = true := by
  exact Cache.check_node (by decide +kernel) good_tree_3_5_14_l_l_l_r_r_l good_tree_3_5_14_l_l_l_r_r_r

theorem good_tree_3_5_14_l_l_l_r : tree_3_5_14_l_l_l_r.check (Cache.guardStep 3 5 5 2 tree_3_5_15) = true := by
  exact Cache.check_node (by decide +kernel) good_tree_3_5_14_l_l_l_r_l good_tree_3_5_14_l_l_l_r_r

theorem good_tree_3_5_14_l_l_l : tree_3_5_14_l_l_l.check (Cache.guardStep 3 5 5 2 tree_3_5_15) = true := by
  exact Cache.check_node (by decide +kernel) good_tree_3_5_14_l_l_l_l good_tree_3_5_14_l_l_l_r

theorem good_tree_3_5_14_l_l_r_l_l_l : tree_3_5_14_l_l_r_l_l_l.check (Cache.guardStep 3 5 5 2 tree_3_5_15) = true := by
  decide +kernel

theorem good_tree_3_5_14_l_l_r_l_l_r : tree_3_5_14_l_l_r_l_l_r.check (Cache.guardStep 3 5 5 2 tree_3_5_15) = true := by
  decide +kernel

theorem good_tree_3_5_14_l_l_r_l_l : tree_3_5_14_l_l_r_l_l.check (Cache.guardStep 3 5 5 2 tree_3_5_15) = true := by
  exact Cache.check_node (by decide +kernel) good_tree_3_5_14_l_l_r_l_l_l good_tree_3_5_14_l_l_r_l_l_r

theorem good_tree_3_5_14_l_l_r_l_r_l : tree_3_5_14_l_l_r_l_r_l.check (Cache.guardStep 3 5 5 2 tree_3_5_15) = true := by
  decide +kernel

theorem good_tree_3_5_14_l_l_r_l_r_r : tree_3_5_14_l_l_r_l_r_r.check (Cache.guardStep 3 5 5 2 tree_3_5_15) = true := by
  decide +kernel

theorem good_tree_3_5_14_l_l_r_l_r : tree_3_5_14_l_l_r_l_r.check (Cache.guardStep 3 5 5 2 tree_3_5_15) = true := by
  exact Cache.check_node (by decide +kernel) good_tree_3_5_14_l_l_r_l_r_l good_tree_3_5_14_l_l_r_l_r_r

theorem good_tree_3_5_14_l_l_r_l : tree_3_5_14_l_l_r_l.check (Cache.guardStep 3 5 5 2 tree_3_5_15) = true := by
  exact Cache.check_node (by decide +kernel) good_tree_3_5_14_l_l_r_l_l good_tree_3_5_14_l_l_r_l_r

theorem good_tree_3_5_14_l_l_r_r_l_l : tree_3_5_14_l_l_r_r_l_l.check (Cache.guardStep 3 5 5 2 tree_3_5_15) = true := by
  decide +kernel

theorem good_tree_3_5_14_l_l_r_r_l_r : tree_3_5_14_l_l_r_r_l_r.check (Cache.guardStep 3 5 5 2 tree_3_5_15) = true := by
  decide +kernel

theorem good_tree_3_5_14_l_l_r_r_l : tree_3_5_14_l_l_r_r_l.check (Cache.guardStep 3 5 5 2 tree_3_5_15) = true := by
  exact Cache.check_node (by decide +kernel) good_tree_3_5_14_l_l_r_r_l_l good_tree_3_5_14_l_l_r_r_l_r

theorem good_tree_3_5_14_l_l_r_r_r_l : tree_3_5_14_l_l_r_r_r_l.check (Cache.guardStep 3 5 5 2 tree_3_5_15) = true := by
  decide +kernel

theorem good_tree_3_5_14_l_l_r_r_r_r : tree_3_5_14_l_l_r_r_r_r.check (Cache.guardStep 3 5 5 2 tree_3_5_15) = true := by
  decide +kernel

theorem good_tree_3_5_14_l_l_r_r_r : tree_3_5_14_l_l_r_r_r.check (Cache.guardStep 3 5 5 2 tree_3_5_15) = true := by
  exact Cache.check_node (by decide +kernel) good_tree_3_5_14_l_l_r_r_r_l good_tree_3_5_14_l_l_r_r_r_r

theorem good_tree_3_5_14_l_l_r_r : tree_3_5_14_l_l_r_r.check (Cache.guardStep 3 5 5 2 tree_3_5_15) = true := by
  exact Cache.check_node (by decide +kernel) good_tree_3_5_14_l_l_r_r_l good_tree_3_5_14_l_l_r_r_r

theorem good_tree_3_5_14_l_l_r : tree_3_5_14_l_l_r.check (Cache.guardStep 3 5 5 2 tree_3_5_15) = true := by
  exact Cache.check_node (by decide +kernel) good_tree_3_5_14_l_l_r_l good_tree_3_5_14_l_l_r_r

theorem good_tree_3_5_14_l_l : tree_3_5_14_l_l.check (Cache.guardStep 3 5 5 2 tree_3_5_15) = true := by
  exact Cache.check_node (by decide +kernel) good_tree_3_5_14_l_l_l good_tree_3_5_14_l_l_r

theorem good_tree_3_5_14_l_r_l_l_l_l : tree_3_5_14_l_r_l_l_l_l.check (Cache.guardStep 3 5 5 2 tree_3_5_15) = true := by
  decide +kernel

theorem good_tree_3_5_14_l_r_l_l_l_r : tree_3_5_14_l_r_l_l_l_r.check (Cache.guardStep 3 5 5 2 tree_3_5_15) = true := by
  decide +kernel

theorem good_tree_3_5_14_l_r_l_l_l : tree_3_5_14_l_r_l_l_l.check (Cache.guardStep 3 5 5 2 tree_3_5_15) = true := by
  exact Cache.check_node (by decide +kernel) good_tree_3_5_14_l_r_l_l_l_l good_tree_3_5_14_l_r_l_l_l_r

theorem good_tree_3_5_14_l_r_l_l_r_l : tree_3_5_14_l_r_l_l_r_l.check (Cache.guardStep 3 5 5 2 tree_3_5_15) = true := by
  decide +kernel

theorem good_tree_3_5_14_l_r_l_l_r_r : tree_3_5_14_l_r_l_l_r_r.check (Cache.guardStep 3 5 5 2 tree_3_5_15) = true := by
  decide +kernel

theorem good_tree_3_5_14_l_r_l_l_r : tree_3_5_14_l_r_l_l_r.check (Cache.guardStep 3 5 5 2 tree_3_5_15) = true := by
  exact Cache.check_node (by decide +kernel) good_tree_3_5_14_l_r_l_l_r_l good_tree_3_5_14_l_r_l_l_r_r

theorem good_tree_3_5_14_l_r_l_l : tree_3_5_14_l_r_l_l.check (Cache.guardStep 3 5 5 2 tree_3_5_15) = true := by
  exact Cache.check_node (by decide +kernel) good_tree_3_5_14_l_r_l_l_l good_tree_3_5_14_l_r_l_l_r

theorem good_tree_3_5_14_l_r_l_r_l_l : tree_3_5_14_l_r_l_r_l_l.check (Cache.guardStep 3 5 5 2 tree_3_5_15) = true := by
  decide +kernel

theorem good_tree_3_5_14_l_r_l_r_l_r : tree_3_5_14_l_r_l_r_l_r.check (Cache.guardStep 3 5 5 2 tree_3_5_15) = true := by
  decide +kernel

theorem good_tree_3_5_14_l_r_l_r_l : tree_3_5_14_l_r_l_r_l.check (Cache.guardStep 3 5 5 2 tree_3_5_15) = true := by
  exact Cache.check_node (by decide +kernel) good_tree_3_5_14_l_r_l_r_l_l good_tree_3_5_14_l_r_l_r_l_r

theorem good_tree_3_5_14_l_r_l_r_r_l : tree_3_5_14_l_r_l_r_r_l.check (Cache.guardStep 3 5 5 2 tree_3_5_15) = true := by
  decide +kernel

theorem good_tree_3_5_14_l_r_l_r_r_r : tree_3_5_14_l_r_l_r_r_r.check (Cache.guardStep 3 5 5 2 tree_3_5_15) = true := by
  decide +kernel

theorem good_tree_3_5_14_l_r_l_r_r : tree_3_5_14_l_r_l_r_r.check (Cache.guardStep 3 5 5 2 tree_3_5_15) = true := by
  exact Cache.check_node (by decide +kernel) good_tree_3_5_14_l_r_l_r_r_l good_tree_3_5_14_l_r_l_r_r_r

theorem good_tree_3_5_14_l_r_l_r : tree_3_5_14_l_r_l_r.check (Cache.guardStep 3 5 5 2 tree_3_5_15) = true := by
  exact Cache.check_node (by decide +kernel) good_tree_3_5_14_l_r_l_r_l good_tree_3_5_14_l_r_l_r_r

theorem good_tree_3_5_14_l_r_l : tree_3_5_14_l_r_l.check (Cache.guardStep 3 5 5 2 tree_3_5_15) = true := by
  exact Cache.check_node (by decide +kernel) good_tree_3_5_14_l_r_l_l good_tree_3_5_14_l_r_l_r

theorem good_tree_3_5_14_l_r_r_l_l_l : tree_3_5_14_l_r_r_l_l_l.check (Cache.guardStep 3 5 5 2 tree_3_5_15) = true := by
  decide +kernel

theorem good_tree_3_5_14_l_r_r_l_l_r : tree_3_5_14_l_r_r_l_l_r.check (Cache.guardStep 3 5 5 2 tree_3_5_15) = true := by
  decide +kernel

theorem good_tree_3_5_14_l_r_r_l_l : tree_3_5_14_l_r_r_l_l.check (Cache.guardStep 3 5 5 2 tree_3_5_15) = true := by
  exact Cache.check_node (by decide +kernel) good_tree_3_5_14_l_r_r_l_l_l good_tree_3_5_14_l_r_r_l_l_r

theorem good_tree_3_5_14_l_r_r_l_r_l : tree_3_5_14_l_r_r_l_r_l.check (Cache.guardStep 3 5 5 2 tree_3_5_15) = true := by
  decide +kernel

theorem good_tree_3_5_14_l_r_r_l_r_r : tree_3_5_14_l_r_r_l_r_r.check (Cache.guardStep 3 5 5 2 tree_3_5_15) = true := by
  decide +kernel

theorem good_tree_3_5_14_l_r_r_l_r : tree_3_5_14_l_r_r_l_r.check (Cache.guardStep 3 5 5 2 tree_3_5_15) = true := by
  exact Cache.check_node (by decide +kernel) good_tree_3_5_14_l_r_r_l_r_l good_tree_3_5_14_l_r_r_l_r_r

theorem good_tree_3_5_14_l_r_r_l : tree_3_5_14_l_r_r_l.check (Cache.guardStep 3 5 5 2 tree_3_5_15) = true := by
  exact Cache.check_node (by decide +kernel) good_tree_3_5_14_l_r_r_l_l good_tree_3_5_14_l_r_r_l_r

theorem good_tree_3_5_14_l_r_r_r_l_l : tree_3_5_14_l_r_r_r_l_l.check (Cache.guardStep 3 5 5 2 tree_3_5_15) = true := by
  decide +kernel

theorem good_tree_3_5_14_l_r_r_r_l_r : tree_3_5_14_l_r_r_r_l_r.check (Cache.guardStep 3 5 5 2 tree_3_5_15) = true := by
  decide +kernel

theorem good_tree_3_5_14_l_r_r_r_l : tree_3_5_14_l_r_r_r_l.check (Cache.guardStep 3 5 5 2 tree_3_5_15) = true := by
  exact Cache.check_node (by decide +kernel) good_tree_3_5_14_l_r_r_r_l_l good_tree_3_5_14_l_r_r_r_l_r

theorem good_tree_3_5_14_l_r_r_r_r : tree_3_5_14_l_r_r_r_r.check (Cache.guardStep 3 5 5 2 tree_3_5_15) = true := by
  decide +kernel

theorem good_tree_3_5_14_l_r_r_r : tree_3_5_14_l_r_r_r.check (Cache.guardStep 3 5 5 2 tree_3_5_15) = true := by
  exact Cache.check_node (by decide +kernel) good_tree_3_5_14_l_r_r_r_l good_tree_3_5_14_l_r_r_r_r

theorem good_tree_3_5_14_l_r_r : tree_3_5_14_l_r_r.check (Cache.guardStep 3 5 5 2 tree_3_5_15) = true := by
  exact Cache.check_node (by decide +kernel) good_tree_3_5_14_l_r_r_l good_tree_3_5_14_l_r_r_r

theorem good_tree_3_5_14_l_r : tree_3_5_14_l_r.check (Cache.guardStep 3 5 5 2 tree_3_5_15) = true := by
  exact Cache.check_node (by decide +kernel) good_tree_3_5_14_l_r_l good_tree_3_5_14_l_r_r

theorem good_tree_3_5_14_l : tree_3_5_14_l.check (Cache.guardStep 3 5 5 2 tree_3_5_15) = true := by
  exact Cache.check_node (by decide +kernel) good_tree_3_5_14_l_l good_tree_3_5_14_l_r

theorem good_tree_3_5_14_r_l_l_l_l_l : tree_3_5_14_r_l_l_l_l_l.check (Cache.guardStep 3 5 5 2 tree_3_5_15) = true := by
  decide +kernel

theorem good_tree_3_5_14_r_l_l_l_l_r : tree_3_5_14_r_l_l_l_l_r.check (Cache.guardStep 3 5 5 2 tree_3_5_15) = true := by
  decide +kernel

theorem good_tree_3_5_14_r_l_l_l_l : tree_3_5_14_r_l_l_l_l.check (Cache.guardStep 3 5 5 2 tree_3_5_15) = true := by
  exact Cache.check_node (by decide +kernel) good_tree_3_5_14_r_l_l_l_l_l good_tree_3_5_14_r_l_l_l_l_r

theorem good_tree_3_5_14_r_l_l_l_r_l : tree_3_5_14_r_l_l_l_r_l.check (Cache.guardStep 3 5 5 2 tree_3_5_15) = true := by
  decide +kernel

theorem good_tree_3_5_14_r_l_l_l_r_r : tree_3_5_14_r_l_l_l_r_r.check (Cache.guardStep 3 5 5 2 tree_3_5_15) = true := by
  decide +kernel

theorem good_tree_3_5_14_r_l_l_l_r : tree_3_5_14_r_l_l_l_r.check (Cache.guardStep 3 5 5 2 tree_3_5_15) = true := by
  exact Cache.check_node (by decide +kernel) good_tree_3_5_14_r_l_l_l_r_l good_tree_3_5_14_r_l_l_l_r_r

theorem good_tree_3_5_14_r_l_l_l : tree_3_5_14_r_l_l_l.check (Cache.guardStep 3 5 5 2 tree_3_5_15) = true := by
  exact Cache.check_node (by decide +kernel) good_tree_3_5_14_r_l_l_l_l good_tree_3_5_14_r_l_l_l_r

theorem good_tree_3_5_14_r_l_l_r_l_l : tree_3_5_14_r_l_l_r_l_l.check (Cache.guardStep 3 5 5 2 tree_3_5_15) = true := by
  decide +kernel

theorem good_tree_3_5_14_r_l_l_r_l_r : tree_3_5_14_r_l_l_r_l_r.check (Cache.guardStep 3 5 5 2 tree_3_5_15) = true := by
  decide +kernel

theorem good_tree_3_5_14_r_l_l_r_l : tree_3_5_14_r_l_l_r_l.check (Cache.guardStep 3 5 5 2 tree_3_5_15) = true := by
  exact Cache.check_node (by decide +kernel) good_tree_3_5_14_r_l_l_r_l_l good_tree_3_5_14_r_l_l_r_l_r

theorem good_tree_3_5_14_r_l_l_r_r_l : tree_3_5_14_r_l_l_r_r_l.check (Cache.guardStep 3 5 5 2 tree_3_5_15) = true := by
  decide +kernel

theorem good_tree_3_5_14_r_l_l_r_r_r : tree_3_5_14_r_l_l_r_r_r.check (Cache.guardStep 3 5 5 2 tree_3_5_15) = true := by
  decide +kernel

theorem good_tree_3_5_14_r_l_l_r_r : tree_3_5_14_r_l_l_r_r.check (Cache.guardStep 3 5 5 2 tree_3_5_15) = true := by
  exact Cache.check_node (by decide +kernel) good_tree_3_5_14_r_l_l_r_r_l good_tree_3_5_14_r_l_l_r_r_r

theorem good_tree_3_5_14_r_l_l_r : tree_3_5_14_r_l_l_r.check (Cache.guardStep 3 5 5 2 tree_3_5_15) = true := by
  exact Cache.check_node (by decide +kernel) good_tree_3_5_14_r_l_l_r_l good_tree_3_5_14_r_l_l_r_r

theorem good_tree_3_5_14_r_l_l : tree_3_5_14_r_l_l.check (Cache.guardStep 3 5 5 2 tree_3_5_15) = true := by
  exact Cache.check_node (by decide +kernel) good_tree_3_5_14_r_l_l_l good_tree_3_5_14_r_l_l_r

theorem good_tree_3_5_14_r_l_r_l_l_l : tree_3_5_14_r_l_r_l_l_l.check (Cache.guardStep 3 5 5 2 tree_3_5_15) = true := by
  decide +kernel

theorem good_tree_3_5_14_r_l_r_l_l_r : tree_3_5_14_r_l_r_l_l_r.check (Cache.guardStep 3 5 5 2 tree_3_5_15) = true := by
  decide +kernel

theorem good_tree_3_5_14_r_l_r_l_l : tree_3_5_14_r_l_r_l_l.check (Cache.guardStep 3 5 5 2 tree_3_5_15) = true := by
  exact Cache.check_node (by decide +kernel) good_tree_3_5_14_r_l_r_l_l_l good_tree_3_5_14_r_l_r_l_l_r

theorem good_tree_3_5_14_r_l_r_l_r_l : tree_3_5_14_r_l_r_l_r_l.check (Cache.guardStep 3 5 5 2 tree_3_5_15) = true := by
  decide +kernel

theorem good_tree_3_5_14_r_l_r_l_r_r : tree_3_5_14_r_l_r_l_r_r.check (Cache.guardStep 3 5 5 2 tree_3_5_15) = true := by
  decide +kernel

theorem good_tree_3_5_14_r_l_r_l_r : tree_3_5_14_r_l_r_l_r.check (Cache.guardStep 3 5 5 2 tree_3_5_15) = true := by
  exact Cache.check_node (by decide +kernel) good_tree_3_5_14_r_l_r_l_r_l good_tree_3_5_14_r_l_r_l_r_r

theorem good_tree_3_5_14_r_l_r_l : tree_3_5_14_r_l_r_l.check (Cache.guardStep 3 5 5 2 tree_3_5_15) = true := by
  exact Cache.check_node (by decide +kernel) good_tree_3_5_14_r_l_r_l_l good_tree_3_5_14_r_l_r_l_r

theorem good_tree_3_5_14_r_l_r_r_l_l : tree_3_5_14_r_l_r_r_l_l.check (Cache.guardStep 3 5 5 2 tree_3_5_15) = true := by
  decide +kernel

theorem good_tree_3_5_14_r_l_r_r_l_r : tree_3_5_14_r_l_r_r_l_r.check (Cache.guardStep 3 5 5 2 tree_3_5_15) = true := by
  decide +kernel

theorem good_tree_3_5_14_r_l_r_r_l : tree_3_5_14_r_l_r_r_l.check (Cache.guardStep 3 5 5 2 tree_3_5_15) = true := by
  exact Cache.check_node (by decide +kernel) good_tree_3_5_14_r_l_r_r_l_l good_tree_3_5_14_r_l_r_r_l_r

theorem good_tree_3_5_14_r_l_r_r_r : tree_3_5_14_r_l_r_r_r.check (Cache.guardStep 3 5 5 2 tree_3_5_15) = true := by
  decide +kernel

theorem good_tree_3_5_14_r_l_r_r : tree_3_5_14_r_l_r_r.check (Cache.guardStep 3 5 5 2 tree_3_5_15) = true := by
  exact Cache.check_node (by decide +kernel) good_tree_3_5_14_r_l_r_r_l good_tree_3_5_14_r_l_r_r_r

theorem good_tree_3_5_14_r_l_r : tree_3_5_14_r_l_r.check (Cache.guardStep 3 5 5 2 tree_3_5_15) = true := by
  exact Cache.check_node (by decide +kernel) good_tree_3_5_14_r_l_r_l good_tree_3_5_14_r_l_r_r

theorem good_tree_3_5_14_r_l : tree_3_5_14_r_l.check (Cache.guardStep 3 5 5 2 tree_3_5_15) = true := by
  exact Cache.check_node (by decide +kernel) good_tree_3_5_14_r_l_l good_tree_3_5_14_r_l_r

theorem good_tree_3_5_14_r_r_l_l_l_l : tree_3_5_14_r_r_l_l_l_l.check (Cache.guardStep 3 5 5 2 tree_3_5_15) = true := by
  decide +kernel

theorem good_tree_3_5_14_r_r_l_l_l_r : tree_3_5_14_r_r_l_l_l_r.check (Cache.guardStep 3 5 5 2 tree_3_5_15) = true := by
  decide +kernel

theorem good_tree_3_5_14_r_r_l_l_l : tree_3_5_14_r_r_l_l_l.check (Cache.guardStep 3 5 5 2 tree_3_5_15) = true := by
  exact Cache.check_node (by decide +kernel) good_tree_3_5_14_r_r_l_l_l_l good_tree_3_5_14_r_r_l_l_l_r

theorem good_tree_3_5_14_r_r_l_l_r_l : tree_3_5_14_r_r_l_l_r_l.check (Cache.guardStep 3 5 5 2 tree_3_5_15) = true := by
  decide +kernel

theorem good_tree_3_5_14_r_r_l_l_r_r : tree_3_5_14_r_r_l_l_r_r.check (Cache.guardStep 3 5 5 2 tree_3_5_15) = true := by
  decide +kernel

theorem good_tree_3_5_14_r_r_l_l_r : tree_3_5_14_r_r_l_l_r.check (Cache.guardStep 3 5 5 2 tree_3_5_15) = true := by
  exact Cache.check_node (by decide +kernel) good_tree_3_5_14_r_r_l_l_r_l good_tree_3_5_14_r_r_l_l_r_r

theorem good_tree_3_5_14_r_r_l_l : tree_3_5_14_r_r_l_l.check (Cache.guardStep 3 5 5 2 tree_3_5_15) = true := by
  exact Cache.check_node (by decide +kernel) good_tree_3_5_14_r_r_l_l_l good_tree_3_5_14_r_r_l_l_r

theorem good_tree_3_5_14_r_r_l_r_l_l : tree_3_5_14_r_r_l_r_l_l.check (Cache.guardStep 3 5 5 2 tree_3_5_15) = true := by
  decide +kernel

theorem good_tree_3_5_14_r_r_l_r_l_r : tree_3_5_14_r_r_l_r_l_r.check (Cache.guardStep 3 5 5 2 tree_3_5_15) = true := by
  decide +kernel

theorem good_tree_3_5_14_r_r_l_r_l : tree_3_5_14_r_r_l_r_l.check (Cache.guardStep 3 5 5 2 tree_3_5_15) = true := by
  exact Cache.check_node (by decide +kernel) good_tree_3_5_14_r_r_l_r_l_l good_tree_3_5_14_r_r_l_r_l_r

theorem good_tree_3_5_14_r_r_l_r_r_l : tree_3_5_14_r_r_l_r_r_l.check (Cache.guardStep 3 5 5 2 tree_3_5_15) = true := by
  decide +kernel

theorem good_tree_3_5_14_r_r_l_r_r_r : tree_3_5_14_r_r_l_r_r_r.check (Cache.guardStep 3 5 5 2 tree_3_5_15) = true := by
  decide +kernel

theorem good_tree_3_5_14_r_r_l_r_r : tree_3_5_14_r_r_l_r_r.check (Cache.guardStep 3 5 5 2 tree_3_5_15) = true := by
  exact Cache.check_node (by decide +kernel) good_tree_3_5_14_r_r_l_r_r_l good_tree_3_5_14_r_r_l_r_r_r

theorem good_tree_3_5_14_r_r_l_r : tree_3_5_14_r_r_l_r.check (Cache.guardStep 3 5 5 2 tree_3_5_15) = true := by
  exact Cache.check_node (by decide +kernel) good_tree_3_5_14_r_r_l_r_l good_tree_3_5_14_r_r_l_r_r

theorem good_tree_3_5_14_r_r_l : tree_3_5_14_r_r_l.check (Cache.guardStep 3 5 5 2 tree_3_5_15) = true := by
  exact Cache.check_node (by decide +kernel) good_tree_3_5_14_r_r_l_l good_tree_3_5_14_r_r_l_r

theorem good_tree_3_5_14_r_r_r_l_l_l : tree_3_5_14_r_r_r_l_l_l.check (Cache.guardStep 3 5 5 2 tree_3_5_15) = true := by
  decide +kernel

theorem good_tree_3_5_14_r_r_r_l_l_r : tree_3_5_14_r_r_r_l_l_r.check (Cache.guardStep 3 5 5 2 tree_3_5_15) = true := by
  decide +kernel

theorem good_tree_3_5_14_r_r_r_l_l : tree_3_5_14_r_r_r_l_l.check (Cache.guardStep 3 5 5 2 tree_3_5_15) = true := by
  exact Cache.check_node (by decide +kernel) good_tree_3_5_14_r_r_r_l_l_l good_tree_3_5_14_r_r_r_l_l_r

theorem good_tree_3_5_14_r_r_r_l_r_l : tree_3_5_14_r_r_r_l_r_l.check (Cache.guardStep 3 5 5 2 tree_3_5_15) = true := by
  decide +kernel

theorem good_tree_3_5_14_r_r_r_l_r_r : tree_3_5_14_r_r_r_l_r_r.check (Cache.guardStep 3 5 5 2 tree_3_5_15) = true := by
  decide +kernel

theorem good_tree_3_5_14_r_r_r_l_r : tree_3_5_14_r_r_r_l_r.check (Cache.guardStep 3 5 5 2 tree_3_5_15) = true := by
  exact Cache.check_node (by decide +kernel) good_tree_3_5_14_r_r_r_l_r_l good_tree_3_5_14_r_r_r_l_r_r

theorem good_tree_3_5_14_r_r_r_l : tree_3_5_14_r_r_r_l.check (Cache.guardStep 3 5 5 2 tree_3_5_15) = true := by
  exact Cache.check_node (by decide +kernel) good_tree_3_5_14_r_r_r_l_l good_tree_3_5_14_r_r_r_l_r

theorem good_tree_3_5_14_r_r_r_r_l_l : tree_3_5_14_r_r_r_r_l_l.check (Cache.guardStep 3 5 5 2 tree_3_5_15) = true := by
  decide +kernel

theorem good_tree_3_5_14_r_r_r_r_l_r : tree_3_5_14_r_r_r_r_l_r.check (Cache.guardStep 3 5 5 2 tree_3_5_15) = true := by
  decide +kernel

theorem good_tree_3_5_14_r_r_r_r_l : tree_3_5_14_r_r_r_r_l.check (Cache.guardStep 3 5 5 2 tree_3_5_15) = true := by
  exact Cache.check_node (by decide +kernel) good_tree_3_5_14_r_r_r_r_l_l good_tree_3_5_14_r_r_r_r_l_r

theorem good_tree_3_5_14_r_r_r_r_r : tree_3_5_14_r_r_r_r_r.check (Cache.guardStep 3 5 5 2 tree_3_5_15) = true := by
  decide +kernel

theorem good_tree_3_5_14_r_r_r_r : tree_3_5_14_r_r_r_r.check (Cache.guardStep 3 5 5 2 tree_3_5_15) = true := by
  exact Cache.check_node (by decide +kernel) good_tree_3_5_14_r_r_r_r_l good_tree_3_5_14_r_r_r_r_r

theorem good_tree_3_5_14_r_r_r : tree_3_5_14_r_r_r.check (Cache.guardStep 3 5 5 2 tree_3_5_15) = true := by
  exact Cache.check_node (by decide +kernel) good_tree_3_5_14_r_r_r_l good_tree_3_5_14_r_r_r_r

theorem good_tree_3_5_14_r_r : tree_3_5_14_r_r.check (Cache.guardStep 3 5 5 2 tree_3_5_15) = true := by
  exact Cache.check_node (by decide +kernel) good_tree_3_5_14_r_r_l good_tree_3_5_14_r_r_r

theorem good_tree_3_5_14_r : tree_3_5_14_r.check (Cache.guardStep 3 5 5 2 tree_3_5_15) = true := by
  exact Cache.check_node (by decide +kernel) good_tree_3_5_14_r_l good_tree_3_5_14_r_r

theorem good_tree_3_5_14 : tree_3_5_14.check (Cache.guardStep 3 5 5 2 tree_3_5_15) = true := by
  exact Cache.check_node (by decide +kernel) good_tree_3_5_14_l good_tree_3_5_14_r

theorem good_tree_3_5_13_l_l_l_l_l : tree_3_5_13_l_l_l_l_l.check (Cache.guardStep 3 5 5 1 tree_3_5_14) = true := by
  decide +kernel

theorem good_tree_3_5_13_l_l_l_l_r : tree_3_5_13_l_l_l_l_r.check (Cache.guardStep 3 5 5 1 tree_3_5_14) = true := by
  decide +kernel

theorem good_tree_3_5_13_l_l_l_l : tree_3_5_13_l_l_l_l.check (Cache.guardStep 3 5 5 1 tree_3_5_14) = true := by
  exact Cache.check_node (by decide +kernel) good_tree_3_5_13_l_l_l_l_l good_tree_3_5_13_l_l_l_l_r

theorem good_tree_3_5_13_l_l_l_r_l : tree_3_5_13_l_l_l_r_l.check (Cache.guardStep 3 5 5 1 tree_3_5_14) = true := by
  decide +kernel

theorem good_tree_3_5_13_l_l_l_r_r : tree_3_5_13_l_l_l_r_r.check (Cache.guardStep 3 5 5 1 tree_3_5_14) = true := by
  decide +kernel

theorem good_tree_3_5_13_l_l_l_r : tree_3_5_13_l_l_l_r.check (Cache.guardStep 3 5 5 1 tree_3_5_14) = true := by
  exact Cache.check_node (by decide +kernel) good_tree_3_5_13_l_l_l_r_l good_tree_3_5_13_l_l_l_r_r

theorem good_tree_3_5_13_l_l_l : tree_3_5_13_l_l_l.check (Cache.guardStep 3 5 5 1 tree_3_5_14) = true := by
  exact Cache.check_node (by decide +kernel) good_tree_3_5_13_l_l_l_l good_tree_3_5_13_l_l_l_r

theorem good_tree_3_5_13_l_l_r_l_l : tree_3_5_13_l_l_r_l_l.check (Cache.guardStep 3 5 5 1 tree_3_5_14) = true := by
  decide +kernel

theorem good_tree_3_5_13_l_l_r_l_r : tree_3_5_13_l_l_r_l_r.check (Cache.guardStep 3 5 5 1 tree_3_5_14) = true := by
  decide +kernel

theorem good_tree_3_5_13_l_l_r_l : tree_3_5_13_l_l_r_l.check (Cache.guardStep 3 5 5 1 tree_3_5_14) = true := by
  exact Cache.check_node (by decide +kernel) good_tree_3_5_13_l_l_r_l_l good_tree_3_5_13_l_l_r_l_r

theorem good_tree_3_5_13_l_l_r_r_l : tree_3_5_13_l_l_r_r_l.check (Cache.guardStep 3 5 5 1 tree_3_5_14) = true := by
  decide +kernel

theorem good_tree_3_5_13_l_l_r_r_r : tree_3_5_13_l_l_r_r_r.check (Cache.guardStep 3 5 5 1 tree_3_5_14) = true := by
  decide +kernel

theorem good_tree_3_5_13_l_l_r_r : tree_3_5_13_l_l_r_r.check (Cache.guardStep 3 5 5 1 tree_3_5_14) = true := by
  exact Cache.check_node (by decide +kernel) good_tree_3_5_13_l_l_r_r_l good_tree_3_5_13_l_l_r_r_r

theorem good_tree_3_5_13_l_l_r : tree_3_5_13_l_l_r.check (Cache.guardStep 3 5 5 1 tree_3_5_14) = true := by
  exact Cache.check_node (by decide +kernel) good_tree_3_5_13_l_l_r_l good_tree_3_5_13_l_l_r_r

theorem good_tree_3_5_13_l_l : tree_3_5_13_l_l.check (Cache.guardStep 3 5 5 1 tree_3_5_14) = true := by
  exact Cache.check_node (by decide +kernel) good_tree_3_5_13_l_l_l good_tree_3_5_13_l_l_r

theorem good_tree_3_5_13_l_r_l_l_l : tree_3_5_13_l_r_l_l_l.check (Cache.guardStep 3 5 5 1 tree_3_5_14) = true := by
  decide +kernel

theorem good_tree_3_5_13_l_r_l_l_r : tree_3_5_13_l_r_l_l_r.check (Cache.guardStep 3 5 5 1 tree_3_5_14) = true := by
  decide +kernel

theorem good_tree_3_5_13_l_r_l_l : tree_3_5_13_l_r_l_l.check (Cache.guardStep 3 5 5 1 tree_3_5_14) = true := by
  exact Cache.check_node (by decide +kernel) good_tree_3_5_13_l_r_l_l_l good_tree_3_5_13_l_r_l_l_r

theorem good_tree_3_5_13_l_r_l_r_l : tree_3_5_13_l_r_l_r_l.check (Cache.guardStep 3 5 5 1 tree_3_5_14) = true := by
  decide +kernel

theorem good_tree_3_5_13_l_r_l_r_r : tree_3_5_13_l_r_l_r_r.check (Cache.guardStep 3 5 5 1 tree_3_5_14) = true := by
  decide +kernel

theorem good_tree_3_5_13_l_r_l_r : tree_3_5_13_l_r_l_r.check (Cache.guardStep 3 5 5 1 tree_3_5_14) = true := by
  exact Cache.check_node (by decide +kernel) good_tree_3_5_13_l_r_l_r_l good_tree_3_5_13_l_r_l_r_r

theorem good_tree_3_5_13_l_r_l : tree_3_5_13_l_r_l.check (Cache.guardStep 3 5 5 1 tree_3_5_14) = true := by
  exact Cache.check_node (by decide +kernel) good_tree_3_5_13_l_r_l_l good_tree_3_5_13_l_r_l_r

theorem good_tree_3_5_13_l_r_r_l_l : tree_3_5_13_l_r_r_l_l.check (Cache.guardStep 3 5 5 1 tree_3_5_14) = true := by
  decide +kernel

theorem good_tree_3_5_13_l_r_r_l_r : tree_3_5_13_l_r_r_l_r.check (Cache.guardStep 3 5 5 1 tree_3_5_14) = true := by
  decide +kernel

theorem good_tree_3_5_13_l_r_r_l : tree_3_5_13_l_r_r_l.check (Cache.guardStep 3 5 5 1 tree_3_5_14) = true := by
  exact Cache.check_node (by decide +kernel) good_tree_3_5_13_l_r_r_l_l good_tree_3_5_13_l_r_r_l_r

theorem good_tree_3_5_13_l_r_r_r_l : tree_3_5_13_l_r_r_r_l.check (Cache.guardStep 3 5 5 1 tree_3_5_14) = true := by
  decide +kernel

theorem good_tree_3_5_13_l_r_r_r_r : tree_3_5_13_l_r_r_r_r.check (Cache.guardStep 3 5 5 1 tree_3_5_14) = true := by
  decide +kernel

theorem good_tree_3_5_13_l_r_r_r : tree_3_5_13_l_r_r_r.check (Cache.guardStep 3 5 5 1 tree_3_5_14) = true := by
  exact Cache.check_node (by decide +kernel) good_tree_3_5_13_l_r_r_r_l good_tree_3_5_13_l_r_r_r_r

theorem good_tree_3_5_13_l_r_r : tree_3_5_13_l_r_r.check (Cache.guardStep 3 5 5 1 tree_3_5_14) = true := by
  exact Cache.check_node (by decide +kernel) good_tree_3_5_13_l_r_r_l good_tree_3_5_13_l_r_r_r

theorem good_tree_3_5_13_l_r : tree_3_5_13_l_r.check (Cache.guardStep 3 5 5 1 tree_3_5_14) = true := by
  exact Cache.check_node (by decide +kernel) good_tree_3_5_13_l_r_l good_tree_3_5_13_l_r_r

theorem good_tree_3_5_13_l : tree_3_5_13_l.check (Cache.guardStep 3 5 5 1 tree_3_5_14) = true := by
  exact Cache.check_node (by decide +kernel) good_tree_3_5_13_l_l good_tree_3_5_13_l_r

theorem good_tree_3_5_13_r_l_l_l_l : tree_3_5_13_r_l_l_l_l.check (Cache.guardStep 3 5 5 1 tree_3_5_14) = true := by
  decide +kernel

theorem good_tree_3_5_13_r_l_l_l_r : tree_3_5_13_r_l_l_l_r.check (Cache.guardStep 3 5 5 1 tree_3_5_14) = true := by
  decide +kernel

theorem good_tree_3_5_13_r_l_l_l : tree_3_5_13_r_l_l_l.check (Cache.guardStep 3 5 5 1 tree_3_5_14) = true := by
  exact Cache.check_node (by decide +kernel) good_tree_3_5_13_r_l_l_l_l good_tree_3_5_13_r_l_l_l_r

theorem good_tree_3_5_13_r_l_l_r_l : tree_3_5_13_r_l_l_r_l.check (Cache.guardStep 3 5 5 1 tree_3_5_14) = true := by
  decide +kernel

theorem good_tree_3_5_13_r_l_l_r_r : tree_3_5_13_r_l_l_r_r.check (Cache.guardStep 3 5 5 1 tree_3_5_14) = true := by
  decide +kernel

theorem good_tree_3_5_13_r_l_l_r : tree_3_5_13_r_l_l_r.check (Cache.guardStep 3 5 5 1 tree_3_5_14) = true := by
  exact Cache.check_node (by decide +kernel) good_tree_3_5_13_r_l_l_r_l good_tree_3_5_13_r_l_l_r_r

theorem good_tree_3_5_13_r_l_l : tree_3_5_13_r_l_l.check (Cache.guardStep 3 5 5 1 tree_3_5_14) = true := by
  exact Cache.check_node (by decide +kernel) good_tree_3_5_13_r_l_l_l good_tree_3_5_13_r_l_l_r

theorem good_tree_3_5_13_r_l_r_l_l : tree_3_5_13_r_l_r_l_l.check (Cache.guardStep 3 5 5 1 tree_3_5_14) = true := by
  decide +kernel

theorem good_tree_3_5_13_r_l_r_l_r : tree_3_5_13_r_l_r_l_r.check (Cache.guardStep 3 5 5 1 tree_3_5_14) = true := by
  decide +kernel

theorem good_tree_3_5_13_r_l_r_l : tree_3_5_13_r_l_r_l.check (Cache.guardStep 3 5 5 1 tree_3_5_14) = true := by
  exact Cache.check_node (by decide +kernel) good_tree_3_5_13_r_l_r_l_l good_tree_3_5_13_r_l_r_l_r

theorem good_tree_3_5_13_r_l_r_r_l : tree_3_5_13_r_l_r_r_l.check (Cache.guardStep 3 5 5 1 tree_3_5_14) = true := by
  decide +kernel

theorem good_tree_3_5_13_r_l_r_r_r : tree_3_5_13_r_l_r_r_r.check (Cache.guardStep 3 5 5 1 tree_3_5_14) = true := by
  decide +kernel

theorem good_tree_3_5_13_r_l_r_r : tree_3_5_13_r_l_r_r.check (Cache.guardStep 3 5 5 1 tree_3_5_14) = true := by
  exact Cache.check_node (by decide +kernel) good_tree_3_5_13_r_l_r_r_l good_tree_3_5_13_r_l_r_r_r

theorem good_tree_3_5_13_r_l_r : tree_3_5_13_r_l_r.check (Cache.guardStep 3 5 5 1 tree_3_5_14) = true := by
  exact Cache.check_node (by decide +kernel) good_tree_3_5_13_r_l_r_l good_tree_3_5_13_r_l_r_r

theorem good_tree_3_5_13_r_l : tree_3_5_13_r_l.check (Cache.guardStep 3 5 5 1 tree_3_5_14) = true := by
  exact Cache.check_node (by decide +kernel) good_tree_3_5_13_r_l_l good_tree_3_5_13_r_l_r

theorem good_tree_3_5_13_r_r_l_l_l : tree_3_5_13_r_r_l_l_l.check (Cache.guardStep 3 5 5 1 tree_3_5_14) = true := by
  decide +kernel

theorem good_tree_3_5_13_r_r_l_l_r : tree_3_5_13_r_r_l_l_r.check (Cache.guardStep 3 5 5 1 tree_3_5_14) = true := by
  decide +kernel

theorem good_tree_3_5_13_r_r_l_l : tree_3_5_13_r_r_l_l.check (Cache.guardStep 3 5 5 1 tree_3_5_14) = true := by
  exact Cache.check_node (by decide +kernel) good_tree_3_5_13_r_r_l_l_l good_tree_3_5_13_r_r_l_l_r

theorem good_tree_3_5_13_r_r_l_r_l : tree_3_5_13_r_r_l_r_l.check (Cache.guardStep 3 5 5 1 tree_3_5_14) = true := by
  decide +kernel

theorem good_tree_3_5_13_r_r_l_r_r : tree_3_5_13_r_r_l_r_r.check (Cache.guardStep 3 5 5 1 tree_3_5_14) = true := by
  decide +kernel

theorem good_tree_3_5_13_r_r_l_r : tree_3_5_13_r_r_l_r.check (Cache.guardStep 3 5 5 1 tree_3_5_14) = true := by
  exact Cache.check_node (by decide +kernel) good_tree_3_5_13_r_r_l_r_l good_tree_3_5_13_r_r_l_r_r

theorem good_tree_3_5_13_r_r_l : tree_3_5_13_r_r_l.check (Cache.guardStep 3 5 5 1 tree_3_5_14) = true := by
  exact Cache.check_node (by decide +kernel) good_tree_3_5_13_r_r_l_l good_tree_3_5_13_r_r_l_r

theorem good_tree_3_5_13_r_r_r_l_l : tree_3_5_13_r_r_r_l_l.check (Cache.guardStep 3 5 5 1 tree_3_5_14) = true := by
  decide +kernel

theorem good_tree_3_5_13_r_r_r_l_r : tree_3_5_13_r_r_r_l_r.check (Cache.guardStep 3 5 5 1 tree_3_5_14) = true := by
  decide +kernel

theorem good_tree_3_5_13_r_r_r_l : tree_3_5_13_r_r_r_l.check (Cache.guardStep 3 5 5 1 tree_3_5_14) = true := by
  exact Cache.check_node (by decide +kernel) good_tree_3_5_13_r_r_r_l_l good_tree_3_5_13_r_r_r_l_r

theorem good_tree_3_5_13_r_r_r_r_l : tree_3_5_13_r_r_r_r_l.check (Cache.guardStep 3 5 5 1 tree_3_5_14) = true := by
  decide +kernel

theorem good_tree_3_5_13_r_r_r_r_r : tree_3_5_13_r_r_r_r_r.check (Cache.guardStep 3 5 5 1 tree_3_5_14) = true := by
  decide +kernel

theorem good_tree_3_5_13_r_r_r_r : tree_3_5_13_r_r_r_r.check (Cache.guardStep 3 5 5 1 tree_3_5_14) = true := by
  exact Cache.check_node (by decide +kernel) good_tree_3_5_13_r_r_r_r_l good_tree_3_5_13_r_r_r_r_r

theorem good_tree_3_5_13_r_r_r : tree_3_5_13_r_r_r.check (Cache.guardStep 3 5 5 1 tree_3_5_14) = true := by
  exact Cache.check_node (by decide +kernel) good_tree_3_5_13_r_r_r_l good_tree_3_5_13_r_r_r_r

theorem good_tree_3_5_13_r_r : tree_3_5_13_r_r.check (Cache.guardStep 3 5 5 1 tree_3_5_14) = true := by
  exact Cache.check_node (by decide +kernel) good_tree_3_5_13_r_r_l good_tree_3_5_13_r_r_r

theorem good_tree_3_5_13_r : tree_3_5_13_r.check (Cache.guardStep 3 5 5 1 tree_3_5_14) = true := by
  exact Cache.check_node (by decide +kernel) good_tree_3_5_13_r_l good_tree_3_5_13_r_r

theorem good_tree_3_5_13 : tree_3_5_13.check (Cache.guardStep 3 5 5 1 tree_3_5_14) = true := by
  exact Cache.check_node (by decide +kernel) good_tree_3_5_13_l good_tree_3_5_13_r

theorem good_tree_3_5_12_l_l_l_l_l : tree_3_5_12_l_l_l_l_l.check (Cache.guardStep 3 5 5 0 tree_3_5_13) = true := by
  decide +kernel

theorem good_tree_3_5_12_l_l_l_l_r : tree_3_5_12_l_l_l_l_r.check (Cache.guardStep 3 5 5 0 tree_3_5_13) = true := by
  decide +kernel

theorem good_tree_3_5_12_l_l_l_l : tree_3_5_12_l_l_l_l.check (Cache.guardStep 3 5 5 0 tree_3_5_13) = true := by
  exact Cache.check_node (by decide +kernel) good_tree_3_5_12_l_l_l_l_l good_tree_3_5_12_l_l_l_l_r

theorem good_tree_3_5_12_l_l_l_r_l : tree_3_5_12_l_l_l_r_l.check (Cache.guardStep 3 5 5 0 tree_3_5_13) = true := by
  decide +kernel

theorem good_tree_3_5_12_l_l_l_r_r : tree_3_5_12_l_l_l_r_r.check (Cache.guardStep 3 5 5 0 tree_3_5_13) = true := by
  decide +kernel

theorem good_tree_3_5_12_l_l_l_r : tree_3_5_12_l_l_l_r.check (Cache.guardStep 3 5 5 0 tree_3_5_13) = true := by
  exact Cache.check_node (by decide +kernel) good_tree_3_5_12_l_l_l_r_l good_tree_3_5_12_l_l_l_r_r

theorem good_tree_3_5_12_l_l_l : tree_3_5_12_l_l_l.check (Cache.guardStep 3 5 5 0 tree_3_5_13) = true := by
  exact Cache.check_node (by decide +kernel) good_tree_3_5_12_l_l_l_l good_tree_3_5_12_l_l_l_r

theorem good_tree_3_5_12_l_l_r_l_l : tree_3_5_12_l_l_r_l_l.check (Cache.guardStep 3 5 5 0 tree_3_5_13) = true := by
  decide +kernel

theorem good_tree_3_5_12_l_l_r_l_r : tree_3_5_12_l_l_r_l_r.check (Cache.guardStep 3 5 5 0 tree_3_5_13) = true := by
  decide +kernel

theorem good_tree_3_5_12_l_l_r_l : tree_3_5_12_l_l_r_l.check (Cache.guardStep 3 5 5 0 tree_3_5_13) = true := by
  exact Cache.check_node (by decide +kernel) good_tree_3_5_12_l_l_r_l_l good_tree_3_5_12_l_l_r_l_r

theorem good_tree_3_5_12_l_l_r_r_l : tree_3_5_12_l_l_r_r_l.check (Cache.guardStep 3 5 5 0 tree_3_5_13) = true := by
  decide +kernel

theorem good_tree_3_5_12_l_l_r_r_r : tree_3_5_12_l_l_r_r_r.check (Cache.guardStep 3 5 5 0 tree_3_5_13) = true := by
  decide +kernel

theorem good_tree_3_5_12_l_l_r_r : tree_3_5_12_l_l_r_r.check (Cache.guardStep 3 5 5 0 tree_3_5_13) = true := by
  exact Cache.check_node (by decide +kernel) good_tree_3_5_12_l_l_r_r_l good_tree_3_5_12_l_l_r_r_r

theorem good_tree_3_5_12_l_l_r : tree_3_5_12_l_l_r.check (Cache.guardStep 3 5 5 0 tree_3_5_13) = true := by
  exact Cache.check_node (by decide +kernel) good_tree_3_5_12_l_l_r_l good_tree_3_5_12_l_l_r_r

theorem good_tree_3_5_12_l_l : tree_3_5_12_l_l.check (Cache.guardStep 3 5 5 0 tree_3_5_13) = true := by
  exact Cache.check_node (by decide +kernel) good_tree_3_5_12_l_l_l good_tree_3_5_12_l_l_r

theorem good_tree_3_5_12_l_r_l_l_l : tree_3_5_12_l_r_l_l_l.check (Cache.guardStep 3 5 5 0 tree_3_5_13) = true := by
  decide +kernel

theorem good_tree_3_5_12_l_r_l_l_r : tree_3_5_12_l_r_l_l_r.check (Cache.guardStep 3 5 5 0 tree_3_5_13) = true := by
  decide +kernel

theorem good_tree_3_5_12_l_r_l_l : tree_3_5_12_l_r_l_l.check (Cache.guardStep 3 5 5 0 tree_3_5_13) = true := by
  exact Cache.check_node (by decide +kernel) good_tree_3_5_12_l_r_l_l_l good_tree_3_5_12_l_r_l_l_r

theorem good_tree_3_5_12_l_r_l_r_l : tree_3_5_12_l_r_l_r_l.check (Cache.guardStep 3 5 5 0 tree_3_5_13) = true := by
  decide +kernel

theorem good_tree_3_5_12_l_r_l_r_r : tree_3_5_12_l_r_l_r_r.check (Cache.guardStep 3 5 5 0 tree_3_5_13) = true := by
  decide +kernel

theorem good_tree_3_5_12_l_r_l_r : tree_3_5_12_l_r_l_r.check (Cache.guardStep 3 5 5 0 tree_3_5_13) = true := by
  exact Cache.check_node (by decide +kernel) good_tree_3_5_12_l_r_l_r_l good_tree_3_5_12_l_r_l_r_r

theorem good_tree_3_5_12_l_r_l : tree_3_5_12_l_r_l.check (Cache.guardStep 3 5 5 0 tree_3_5_13) = true := by
  exact Cache.check_node (by decide +kernel) good_tree_3_5_12_l_r_l_l good_tree_3_5_12_l_r_l_r

theorem good_tree_3_5_12_l_r_r_l_l : tree_3_5_12_l_r_r_l_l.check (Cache.guardStep 3 5 5 0 tree_3_5_13) = true := by
  decide +kernel

theorem good_tree_3_5_12_l_r_r_l_r : tree_3_5_12_l_r_r_l_r.check (Cache.guardStep 3 5 5 0 tree_3_5_13) = true := by
  decide +kernel

theorem good_tree_3_5_12_l_r_r_l : tree_3_5_12_l_r_r_l.check (Cache.guardStep 3 5 5 0 tree_3_5_13) = true := by
  exact Cache.check_node (by decide +kernel) good_tree_3_5_12_l_r_r_l_l good_tree_3_5_12_l_r_r_l_r

theorem good_tree_3_5_12_l_r_r_r_l : tree_3_5_12_l_r_r_r_l.check (Cache.guardStep 3 5 5 0 tree_3_5_13) = true := by
  decide +kernel

theorem good_tree_3_5_12_l_r_r_r_r : tree_3_5_12_l_r_r_r_r.check (Cache.guardStep 3 5 5 0 tree_3_5_13) = true := by
  decide +kernel

theorem good_tree_3_5_12_l_r_r_r : tree_3_5_12_l_r_r_r.check (Cache.guardStep 3 5 5 0 tree_3_5_13) = true := by
  exact Cache.check_node (by decide +kernel) good_tree_3_5_12_l_r_r_r_l good_tree_3_5_12_l_r_r_r_r

theorem good_tree_3_5_12_l_r_r : tree_3_5_12_l_r_r.check (Cache.guardStep 3 5 5 0 tree_3_5_13) = true := by
  exact Cache.check_node (by decide +kernel) good_tree_3_5_12_l_r_r_l good_tree_3_5_12_l_r_r_r

theorem good_tree_3_5_12_l_r : tree_3_5_12_l_r.check (Cache.guardStep 3 5 5 0 tree_3_5_13) = true := by
  exact Cache.check_node (by decide +kernel) good_tree_3_5_12_l_r_l good_tree_3_5_12_l_r_r

theorem good_tree_3_5_12_l : tree_3_5_12_l.check (Cache.guardStep 3 5 5 0 tree_3_5_13) = true := by
  exact Cache.check_node (by decide +kernel) good_tree_3_5_12_l_l good_tree_3_5_12_l_r

theorem good_tree_3_5_12_r_l_l_l_l : tree_3_5_12_r_l_l_l_l.check (Cache.guardStep 3 5 5 0 tree_3_5_13) = true := by
  decide +kernel

theorem good_tree_3_5_12_r_l_l_l_r : tree_3_5_12_r_l_l_l_r.check (Cache.guardStep 3 5 5 0 tree_3_5_13) = true := by
  decide +kernel

theorem good_tree_3_5_12_r_l_l_l : tree_3_5_12_r_l_l_l.check (Cache.guardStep 3 5 5 0 tree_3_5_13) = true := by
  exact Cache.check_node (by decide +kernel) good_tree_3_5_12_r_l_l_l_l good_tree_3_5_12_r_l_l_l_r

theorem good_tree_3_5_12_r_l_l_r_l : tree_3_5_12_r_l_l_r_l.check (Cache.guardStep 3 5 5 0 tree_3_5_13) = true := by
  decide +kernel

theorem good_tree_3_5_12_r_l_l_r_r : tree_3_5_12_r_l_l_r_r.check (Cache.guardStep 3 5 5 0 tree_3_5_13) = true := by
  decide +kernel

theorem good_tree_3_5_12_r_l_l_r : tree_3_5_12_r_l_l_r.check (Cache.guardStep 3 5 5 0 tree_3_5_13) = true := by
  exact Cache.check_node (by decide +kernel) good_tree_3_5_12_r_l_l_r_l good_tree_3_5_12_r_l_l_r_r

theorem good_tree_3_5_12_r_l_l : tree_3_5_12_r_l_l.check (Cache.guardStep 3 5 5 0 tree_3_5_13) = true := by
  exact Cache.check_node (by decide +kernel) good_tree_3_5_12_r_l_l_l good_tree_3_5_12_r_l_l_r

theorem good_tree_3_5_12_r_l_r_l_l : tree_3_5_12_r_l_r_l_l.check (Cache.guardStep 3 5 5 0 tree_3_5_13) = true := by
  decide +kernel

theorem good_tree_3_5_12_r_l_r_l_r : tree_3_5_12_r_l_r_l_r.check (Cache.guardStep 3 5 5 0 tree_3_5_13) = true := by
  decide +kernel

theorem good_tree_3_5_12_r_l_r_l : tree_3_5_12_r_l_r_l.check (Cache.guardStep 3 5 5 0 tree_3_5_13) = true := by
  exact Cache.check_node (by decide +kernel) good_tree_3_5_12_r_l_r_l_l good_tree_3_5_12_r_l_r_l_r

theorem good_tree_3_5_12_r_l_r_r_l : tree_3_5_12_r_l_r_r_l.check (Cache.guardStep 3 5 5 0 tree_3_5_13) = true := by
  decide +kernel

theorem good_tree_3_5_12_r_l_r_r_r : tree_3_5_12_r_l_r_r_r.check (Cache.guardStep 3 5 5 0 tree_3_5_13) = true := by
  decide +kernel

theorem good_tree_3_5_12_r_l_r_r : tree_3_5_12_r_l_r_r.check (Cache.guardStep 3 5 5 0 tree_3_5_13) = true := by
  exact Cache.check_node (by decide +kernel) good_tree_3_5_12_r_l_r_r_l good_tree_3_5_12_r_l_r_r_r

theorem good_tree_3_5_12_r_l_r : tree_3_5_12_r_l_r.check (Cache.guardStep 3 5 5 0 tree_3_5_13) = true := by
  exact Cache.check_node (by decide +kernel) good_tree_3_5_12_r_l_r_l good_tree_3_5_12_r_l_r_r

theorem good_tree_3_5_12_r_l : tree_3_5_12_r_l.check (Cache.guardStep 3 5 5 0 tree_3_5_13) = true := by
  exact Cache.check_node (by decide +kernel) good_tree_3_5_12_r_l_l good_tree_3_5_12_r_l_r

theorem good_tree_3_5_12_r_r_l_l_l : tree_3_5_12_r_r_l_l_l.check (Cache.guardStep 3 5 5 0 tree_3_5_13) = true := by
  decide +kernel

theorem good_tree_3_5_12_r_r_l_l_r : tree_3_5_12_r_r_l_l_r.check (Cache.guardStep 3 5 5 0 tree_3_5_13) = true := by
  decide +kernel

theorem good_tree_3_5_12_r_r_l_l : tree_3_5_12_r_r_l_l.check (Cache.guardStep 3 5 5 0 tree_3_5_13) = true := by
  exact Cache.check_node (by decide +kernel) good_tree_3_5_12_r_r_l_l_l good_tree_3_5_12_r_r_l_l_r

theorem good_tree_3_5_12_r_r_l_r_l : tree_3_5_12_r_r_l_r_l.check (Cache.guardStep 3 5 5 0 tree_3_5_13) = true := by
  decide +kernel

theorem good_tree_3_5_12_r_r_l_r_r : tree_3_5_12_r_r_l_r_r.check (Cache.guardStep 3 5 5 0 tree_3_5_13) = true := by
  decide +kernel

theorem good_tree_3_5_12_r_r_l_r : tree_3_5_12_r_r_l_r.check (Cache.guardStep 3 5 5 0 tree_3_5_13) = true := by
  exact Cache.check_node (by decide +kernel) good_tree_3_5_12_r_r_l_r_l good_tree_3_5_12_r_r_l_r_r

theorem good_tree_3_5_12_r_r_l : tree_3_5_12_r_r_l.check (Cache.guardStep 3 5 5 0 tree_3_5_13) = true := by
  exact Cache.check_node (by decide +kernel) good_tree_3_5_12_r_r_l_l good_tree_3_5_12_r_r_l_r

theorem good_tree_3_5_12_r_r_r_l_l : tree_3_5_12_r_r_r_l_l.check (Cache.guardStep 3 5 5 0 tree_3_5_13) = true := by
  decide +kernel

theorem good_tree_3_5_12_r_r_r_l_r : tree_3_5_12_r_r_r_l_r.check (Cache.guardStep 3 5 5 0 tree_3_5_13) = true := by
  decide +kernel

theorem good_tree_3_5_12_r_r_r_l : tree_3_5_12_r_r_r_l.check (Cache.guardStep 3 5 5 0 tree_3_5_13) = true := by
  exact Cache.check_node (by decide +kernel) good_tree_3_5_12_r_r_r_l_l good_tree_3_5_12_r_r_r_l_r

theorem good_tree_3_5_12_r_r_r_r_l : tree_3_5_12_r_r_r_r_l.check (Cache.guardStep 3 5 5 0 tree_3_5_13) = true := by
  decide +kernel

theorem good_tree_3_5_12_r_r_r_r_r : tree_3_5_12_r_r_r_r_r.check (Cache.guardStep 3 5 5 0 tree_3_5_13) = true := by
  decide +kernel

theorem good_tree_3_5_12_r_r_r_r : tree_3_5_12_r_r_r_r.check (Cache.guardStep 3 5 5 0 tree_3_5_13) = true := by
  exact Cache.check_node (by decide +kernel) good_tree_3_5_12_r_r_r_r_l good_tree_3_5_12_r_r_r_r_r

theorem good_tree_3_5_12_r_r_r : tree_3_5_12_r_r_r.check (Cache.guardStep 3 5 5 0 tree_3_5_13) = true := by
  exact Cache.check_node (by decide +kernel) good_tree_3_5_12_r_r_r_l good_tree_3_5_12_r_r_r_r

theorem good_tree_3_5_12_r_r : tree_3_5_12_r_r.check (Cache.guardStep 3 5 5 0 tree_3_5_13) = true := by
  exact Cache.check_node (by decide +kernel) good_tree_3_5_12_r_r_l good_tree_3_5_12_r_r_r

theorem good_tree_3_5_12_r : tree_3_5_12_r.check (Cache.guardStep 3 5 5 0 tree_3_5_13) = true := by
  exact Cache.check_node (by decide +kernel) good_tree_3_5_12_r_l good_tree_3_5_12_r_r

theorem good_tree_3_5_12 : tree_3_5_12.check (Cache.guardStep 3 5 5 0 tree_3_5_13) = true := by
  exact Cache.check_node (by decide +kernel) good_tree_3_5_12_l good_tree_3_5_12_r

theorem good_tree_3_5_11_l_l_l_l : tree_3_5_11_l_l_l_l.check (Cache.guardStep 3 5 4 2 tree_3_5_12) = true := by
  decide +kernel

theorem good_tree_3_5_11_l_l_l_r : tree_3_5_11_l_l_l_r.check (Cache.guardStep 3 5 4 2 tree_3_5_12) = true := by
  decide +kernel

theorem good_tree_3_5_11_l_l_l : tree_3_5_11_l_l_l.check (Cache.guardStep 3 5 4 2 tree_3_5_12) = true := by
  exact Cache.check_node (by decide +kernel) good_tree_3_5_11_l_l_l_l good_tree_3_5_11_l_l_l_r

theorem good_tree_3_5_11_l_l_r_l : tree_3_5_11_l_l_r_l.check (Cache.guardStep 3 5 4 2 tree_3_5_12) = true := by
  decide +kernel

theorem good_tree_3_5_11_l_l_r_r : tree_3_5_11_l_l_r_r.check (Cache.guardStep 3 5 4 2 tree_3_5_12) = true := by
  decide +kernel

theorem good_tree_3_5_11_l_l_r : tree_3_5_11_l_l_r.check (Cache.guardStep 3 5 4 2 tree_3_5_12) = true := by
  exact Cache.check_node (by decide +kernel) good_tree_3_5_11_l_l_r_l good_tree_3_5_11_l_l_r_r

theorem good_tree_3_5_11_l_l : tree_3_5_11_l_l.check (Cache.guardStep 3 5 4 2 tree_3_5_12) = true := by
  exact Cache.check_node (by decide +kernel) good_tree_3_5_11_l_l_l good_tree_3_5_11_l_l_r

theorem good_tree_3_5_11_l_r_l_l : tree_3_5_11_l_r_l_l.check (Cache.guardStep 3 5 4 2 tree_3_5_12) = true := by
  decide +kernel

theorem good_tree_3_5_11_l_r_l_r : tree_3_5_11_l_r_l_r.check (Cache.guardStep 3 5 4 2 tree_3_5_12) = true := by
  decide +kernel

theorem good_tree_3_5_11_l_r_l : tree_3_5_11_l_r_l.check (Cache.guardStep 3 5 4 2 tree_3_5_12) = true := by
  exact Cache.check_node (by decide +kernel) good_tree_3_5_11_l_r_l_l good_tree_3_5_11_l_r_l_r

theorem good_tree_3_5_11_l_r_r_l : tree_3_5_11_l_r_r_l.check (Cache.guardStep 3 5 4 2 tree_3_5_12) = true := by
  decide +kernel

theorem good_tree_3_5_11_l_r_r_r : tree_3_5_11_l_r_r_r.check (Cache.guardStep 3 5 4 2 tree_3_5_12) = true := by
  decide +kernel

theorem good_tree_3_5_11_l_r_r : tree_3_5_11_l_r_r.check (Cache.guardStep 3 5 4 2 tree_3_5_12) = true := by
  exact Cache.check_node (by decide +kernel) good_tree_3_5_11_l_r_r_l good_tree_3_5_11_l_r_r_r

theorem good_tree_3_5_11_l_r : tree_3_5_11_l_r.check (Cache.guardStep 3 5 4 2 tree_3_5_12) = true := by
  exact Cache.check_node (by decide +kernel) good_tree_3_5_11_l_r_l good_tree_3_5_11_l_r_r

theorem good_tree_3_5_11_l : tree_3_5_11_l.check (Cache.guardStep 3 5 4 2 tree_3_5_12) = true := by
  exact Cache.check_node (by decide +kernel) good_tree_3_5_11_l_l good_tree_3_5_11_l_r

theorem good_tree_3_5_11_r_l_l_l : tree_3_5_11_r_l_l_l.check (Cache.guardStep 3 5 4 2 tree_3_5_12) = true := by
  decide +kernel

theorem good_tree_3_5_11_r_l_l_r : tree_3_5_11_r_l_l_r.check (Cache.guardStep 3 5 4 2 tree_3_5_12) = true := by
  decide +kernel

theorem good_tree_3_5_11_r_l_l : tree_3_5_11_r_l_l.check (Cache.guardStep 3 5 4 2 tree_3_5_12) = true := by
  exact Cache.check_node (by decide +kernel) good_tree_3_5_11_r_l_l_l good_tree_3_5_11_r_l_l_r

theorem good_tree_3_5_11_r_l_r_l : tree_3_5_11_r_l_r_l.check (Cache.guardStep 3 5 4 2 tree_3_5_12) = true := by
  decide +kernel

theorem good_tree_3_5_11_r_l_r_r : tree_3_5_11_r_l_r_r.check (Cache.guardStep 3 5 4 2 tree_3_5_12) = true := by
  decide +kernel

theorem good_tree_3_5_11_r_l_r : tree_3_5_11_r_l_r.check (Cache.guardStep 3 5 4 2 tree_3_5_12) = true := by
  exact Cache.check_node (by decide +kernel) good_tree_3_5_11_r_l_r_l good_tree_3_5_11_r_l_r_r

theorem good_tree_3_5_11_r_l : tree_3_5_11_r_l.check (Cache.guardStep 3 5 4 2 tree_3_5_12) = true := by
  exact Cache.check_node (by decide +kernel) good_tree_3_5_11_r_l_l good_tree_3_5_11_r_l_r

theorem good_tree_3_5_11_r_r_l_l : tree_3_5_11_r_r_l_l.check (Cache.guardStep 3 5 4 2 tree_3_5_12) = true := by
  decide +kernel

theorem good_tree_3_5_11_r_r_l_r : tree_3_5_11_r_r_l_r.check (Cache.guardStep 3 5 4 2 tree_3_5_12) = true := by
  decide +kernel

theorem good_tree_3_5_11_r_r_l : tree_3_5_11_r_r_l.check (Cache.guardStep 3 5 4 2 tree_3_5_12) = true := by
  exact Cache.check_node (by decide +kernel) good_tree_3_5_11_r_r_l_l good_tree_3_5_11_r_r_l_r

theorem good_tree_3_5_11_r_r_r_l : tree_3_5_11_r_r_r_l.check (Cache.guardStep 3 5 4 2 tree_3_5_12) = true := by
  decide +kernel

theorem good_tree_3_5_11_r_r_r_r : tree_3_5_11_r_r_r_r.check (Cache.guardStep 3 5 4 2 tree_3_5_12) = true := by
  decide +kernel

theorem good_tree_3_5_11_r_r_r : tree_3_5_11_r_r_r.check (Cache.guardStep 3 5 4 2 tree_3_5_12) = true := by
  exact Cache.check_node (by decide +kernel) good_tree_3_5_11_r_r_r_l good_tree_3_5_11_r_r_r_r

theorem good_tree_3_5_11_r_r : tree_3_5_11_r_r.check (Cache.guardStep 3 5 4 2 tree_3_5_12) = true := by
  exact Cache.check_node (by decide +kernel) good_tree_3_5_11_r_r_l good_tree_3_5_11_r_r_r

theorem good_tree_3_5_11_r : tree_3_5_11_r.check (Cache.guardStep 3 5 4 2 tree_3_5_12) = true := by
  exact Cache.check_node (by decide +kernel) good_tree_3_5_11_r_l good_tree_3_5_11_r_r

theorem good_tree_3_5_11 : tree_3_5_11.check (Cache.guardStep 3 5 4 2 tree_3_5_12) = true := by
  exact Cache.check_node (by decide +kernel) good_tree_3_5_11_l good_tree_3_5_11_r

theorem good_tree_3_5_10_l_l_l_l : tree_3_5_10_l_l_l_l.check (Cache.guardStep 3 5 4 1 tree_3_5_11) = true := by
  decide +kernel

theorem good_tree_3_5_10_l_l_l_r : tree_3_5_10_l_l_l_r.check (Cache.guardStep 3 5 4 1 tree_3_5_11) = true := by
  decide +kernel

theorem good_tree_3_5_10_l_l_l : tree_3_5_10_l_l_l.check (Cache.guardStep 3 5 4 1 tree_3_5_11) = true := by
  exact Cache.check_node (by decide +kernel) good_tree_3_5_10_l_l_l_l good_tree_3_5_10_l_l_l_r

theorem good_tree_3_5_10_l_l_r_l : tree_3_5_10_l_l_r_l.check (Cache.guardStep 3 5 4 1 tree_3_5_11) = true := by
  decide +kernel

theorem good_tree_3_5_10_l_l_r_r : tree_3_5_10_l_l_r_r.check (Cache.guardStep 3 5 4 1 tree_3_5_11) = true := by
  decide +kernel

theorem good_tree_3_5_10_l_l_r : tree_3_5_10_l_l_r.check (Cache.guardStep 3 5 4 1 tree_3_5_11) = true := by
  exact Cache.check_node (by decide +kernel) good_tree_3_5_10_l_l_r_l good_tree_3_5_10_l_l_r_r

theorem good_tree_3_5_10_l_l : tree_3_5_10_l_l.check (Cache.guardStep 3 5 4 1 tree_3_5_11) = true := by
  exact Cache.check_node (by decide +kernel) good_tree_3_5_10_l_l_l good_tree_3_5_10_l_l_r

theorem good_tree_3_5_10_l_r_l_l : tree_3_5_10_l_r_l_l.check (Cache.guardStep 3 5 4 1 tree_3_5_11) = true := by
  decide +kernel

theorem good_tree_3_5_10_l_r_l_r : tree_3_5_10_l_r_l_r.check (Cache.guardStep 3 5 4 1 tree_3_5_11) = true := by
  decide +kernel

theorem good_tree_3_5_10_l_r_l : tree_3_5_10_l_r_l.check (Cache.guardStep 3 5 4 1 tree_3_5_11) = true := by
  exact Cache.check_node (by decide +kernel) good_tree_3_5_10_l_r_l_l good_tree_3_5_10_l_r_l_r

theorem good_tree_3_5_10_l_r_r_l : tree_3_5_10_l_r_r_l.check (Cache.guardStep 3 5 4 1 tree_3_5_11) = true := by
  decide +kernel

theorem good_tree_3_5_10_l_r_r_r : tree_3_5_10_l_r_r_r.check (Cache.guardStep 3 5 4 1 tree_3_5_11) = true := by
  decide +kernel

theorem good_tree_3_5_10_l_r_r : tree_3_5_10_l_r_r.check (Cache.guardStep 3 5 4 1 tree_3_5_11) = true := by
  exact Cache.check_node (by decide +kernel) good_tree_3_5_10_l_r_r_l good_tree_3_5_10_l_r_r_r

theorem good_tree_3_5_10_l_r : tree_3_5_10_l_r.check (Cache.guardStep 3 5 4 1 tree_3_5_11) = true := by
  exact Cache.check_node (by decide +kernel) good_tree_3_5_10_l_r_l good_tree_3_5_10_l_r_r

theorem good_tree_3_5_10_l : tree_3_5_10_l.check (Cache.guardStep 3 5 4 1 tree_3_5_11) = true := by
  exact Cache.check_node (by decide +kernel) good_tree_3_5_10_l_l good_tree_3_5_10_l_r

theorem good_tree_3_5_10_r_l_l_l : tree_3_5_10_r_l_l_l.check (Cache.guardStep 3 5 4 1 tree_3_5_11) = true := by
  decide +kernel

theorem good_tree_3_5_10_r_l_l_r : tree_3_5_10_r_l_l_r.check (Cache.guardStep 3 5 4 1 tree_3_5_11) = true := by
  decide +kernel

theorem good_tree_3_5_10_r_l_l : tree_3_5_10_r_l_l.check (Cache.guardStep 3 5 4 1 tree_3_5_11) = true := by
  exact Cache.check_node (by decide +kernel) good_tree_3_5_10_r_l_l_l good_tree_3_5_10_r_l_l_r

theorem good_tree_3_5_10_r_l_r_l : tree_3_5_10_r_l_r_l.check (Cache.guardStep 3 5 4 1 tree_3_5_11) = true := by
  decide +kernel

theorem good_tree_3_5_10_r_l_r_r : tree_3_5_10_r_l_r_r.check (Cache.guardStep 3 5 4 1 tree_3_5_11) = true := by
  decide +kernel

theorem good_tree_3_5_10_r_l_r : tree_3_5_10_r_l_r.check (Cache.guardStep 3 5 4 1 tree_3_5_11) = true := by
  exact Cache.check_node (by decide +kernel) good_tree_3_5_10_r_l_r_l good_tree_3_5_10_r_l_r_r

theorem good_tree_3_5_10_r_l : tree_3_5_10_r_l.check (Cache.guardStep 3 5 4 1 tree_3_5_11) = true := by
  exact Cache.check_node (by decide +kernel) good_tree_3_5_10_r_l_l good_tree_3_5_10_r_l_r

theorem good_tree_3_5_10_r_r_l_l : tree_3_5_10_r_r_l_l.check (Cache.guardStep 3 5 4 1 tree_3_5_11) = true := by
  decide +kernel

theorem good_tree_3_5_10_r_r_l_r : tree_3_5_10_r_r_l_r.check (Cache.guardStep 3 5 4 1 tree_3_5_11) = true := by
  decide +kernel

theorem good_tree_3_5_10_r_r_l : tree_3_5_10_r_r_l.check (Cache.guardStep 3 5 4 1 tree_3_5_11) = true := by
  exact Cache.check_node (by decide +kernel) good_tree_3_5_10_r_r_l_l good_tree_3_5_10_r_r_l_r

theorem good_tree_3_5_10_r_r_r_l : tree_3_5_10_r_r_r_l.check (Cache.guardStep 3 5 4 1 tree_3_5_11) = true := by
  decide +kernel

theorem good_tree_3_5_10_r_r_r_r : tree_3_5_10_r_r_r_r.check (Cache.guardStep 3 5 4 1 tree_3_5_11) = true := by
  decide +kernel

theorem good_tree_3_5_10_r_r_r : tree_3_5_10_r_r_r.check (Cache.guardStep 3 5 4 1 tree_3_5_11) = true := by
  exact Cache.check_node (by decide +kernel) good_tree_3_5_10_r_r_r_l good_tree_3_5_10_r_r_r_r

theorem good_tree_3_5_10_r_r : tree_3_5_10_r_r.check (Cache.guardStep 3 5 4 1 tree_3_5_11) = true := by
  exact Cache.check_node (by decide +kernel) good_tree_3_5_10_r_r_l good_tree_3_5_10_r_r_r

theorem good_tree_3_5_10_r : tree_3_5_10_r.check (Cache.guardStep 3 5 4 1 tree_3_5_11) = true := by
  exact Cache.check_node (by decide +kernel) good_tree_3_5_10_r_l good_tree_3_5_10_r_r

theorem good_tree_3_5_10 : tree_3_5_10.check (Cache.guardStep 3 5 4 1 tree_3_5_11) = true := by
  exact Cache.check_node (by decide +kernel) good_tree_3_5_10_l good_tree_3_5_10_r

theorem good_tree_3_5_9_l_l_l_l : tree_3_5_9_l_l_l_l.check (Cache.guardStep 3 5 4 0 tree_3_5_10) = true := by
  decide +kernel

theorem good_tree_3_5_9_l_l_l_r : tree_3_5_9_l_l_l_r.check (Cache.guardStep 3 5 4 0 tree_3_5_10) = true := by
  decide +kernel

theorem good_tree_3_5_9_l_l_l : tree_3_5_9_l_l_l.check (Cache.guardStep 3 5 4 0 tree_3_5_10) = true := by
  exact Cache.check_node (by decide +kernel) good_tree_3_5_9_l_l_l_l good_tree_3_5_9_l_l_l_r

theorem good_tree_3_5_9_l_l_r_l : tree_3_5_9_l_l_r_l.check (Cache.guardStep 3 5 4 0 tree_3_5_10) = true := by
  decide +kernel

theorem good_tree_3_5_9_l_l_r_r : tree_3_5_9_l_l_r_r.check (Cache.guardStep 3 5 4 0 tree_3_5_10) = true := by
  decide +kernel

theorem good_tree_3_5_9_l_l_r : tree_3_5_9_l_l_r.check (Cache.guardStep 3 5 4 0 tree_3_5_10) = true := by
  exact Cache.check_node (by decide +kernel) good_tree_3_5_9_l_l_r_l good_tree_3_5_9_l_l_r_r

theorem good_tree_3_5_9_l_l : tree_3_5_9_l_l.check (Cache.guardStep 3 5 4 0 tree_3_5_10) = true := by
  exact Cache.check_node (by decide +kernel) good_tree_3_5_9_l_l_l good_tree_3_5_9_l_l_r

theorem good_tree_3_5_9_l_r_l_l : tree_3_5_9_l_r_l_l.check (Cache.guardStep 3 5 4 0 tree_3_5_10) = true := by
  decide +kernel

theorem good_tree_3_5_9_l_r_l_r : tree_3_5_9_l_r_l_r.check (Cache.guardStep 3 5 4 0 tree_3_5_10) = true := by
  decide +kernel

theorem good_tree_3_5_9_l_r_l : tree_3_5_9_l_r_l.check (Cache.guardStep 3 5 4 0 tree_3_5_10) = true := by
  exact Cache.check_node (by decide +kernel) good_tree_3_5_9_l_r_l_l good_tree_3_5_9_l_r_l_r

theorem good_tree_3_5_9_l_r_r_l : tree_3_5_9_l_r_r_l.check (Cache.guardStep 3 5 4 0 tree_3_5_10) = true := by
  decide +kernel

theorem good_tree_3_5_9_l_r_r_r : tree_3_5_9_l_r_r_r.check (Cache.guardStep 3 5 4 0 tree_3_5_10) = true := by
  decide +kernel

theorem good_tree_3_5_9_l_r_r : tree_3_5_9_l_r_r.check (Cache.guardStep 3 5 4 0 tree_3_5_10) = true := by
  exact Cache.check_node (by decide +kernel) good_tree_3_5_9_l_r_r_l good_tree_3_5_9_l_r_r_r

theorem good_tree_3_5_9_l_r : tree_3_5_9_l_r.check (Cache.guardStep 3 5 4 0 tree_3_5_10) = true := by
  exact Cache.check_node (by decide +kernel) good_tree_3_5_9_l_r_l good_tree_3_5_9_l_r_r

theorem good_tree_3_5_9_l : tree_3_5_9_l.check (Cache.guardStep 3 5 4 0 tree_3_5_10) = true := by
  exact Cache.check_node (by decide +kernel) good_tree_3_5_9_l_l good_tree_3_5_9_l_r

theorem good_tree_3_5_9_r_l_l_l : tree_3_5_9_r_l_l_l.check (Cache.guardStep 3 5 4 0 tree_3_5_10) = true := by
  decide +kernel

theorem good_tree_3_5_9_r_l_l_r : tree_3_5_9_r_l_l_r.check (Cache.guardStep 3 5 4 0 tree_3_5_10) = true := by
  decide +kernel

theorem good_tree_3_5_9_r_l_l : tree_3_5_9_r_l_l.check (Cache.guardStep 3 5 4 0 tree_3_5_10) = true := by
  exact Cache.check_node (by decide +kernel) good_tree_3_5_9_r_l_l_l good_tree_3_5_9_r_l_l_r

theorem good_tree_3_5_9_r_l_r_l : tree_3_5_9_r_l_r_l.check (Cache.guardStep 3 5 4 0 tree_3_5_10) = true := by
  decide +kernel

theorem good_tree_3_5_9_r_l_r_r : tree_3_5_9_r_l_r_r.check (Cache.guardStep 3 5 4 0 tree_3_5_10) = true := by
  decide +kernel

theorem good_tree_3_5_9_r_l_r : tree_3_5_9_r_l_r.check (Cache.guardStep 3 5 4 0 tree_3_5_10) = true := by
  exact Cache.check_node (by decide +kernel) good_tree_3_5_9_r_l_r_l good_tree_3_5_9_r_l_r_r

theorem good_tree_3_5_9_r_l : tree_3_5_9_r_l.check (Cache.guardStep 3 5 4 0 tree_3_5_10) = true := by
  exact Cache.check_node (by decide +kernel) good_tree_3_5_9_r_l_l good_tree_3_5_9_r_l_r

theorem good_tree_3_5_9_r_r_l_l : tree_3_5_9_r_r_l_l.check (Cache.guardStep 3 5 4 0 tree_3_5_10) = true := by
  decide +kernel

theorem good_tree_3_5_9_r_r_l_r : tree_3_5_9_r_r_l_r.check (Cache.guardStep 3 5 4 0 tree_3_5_10) = true := by
  decide +kernel

theorem good_tree_3_5_9_r_r_l : tree_3_5_9_r_r_l.check (Cache.guardStep 3 5 4 0 tree_3_5_10) = true := by
  exact Cache.check_node (by decide +kernel) good_tree_3_5_9_r_r_l_l good_tree_3_5_9_r_r_l_r

theorem good_tree_3_5_9_r_r_r_l : tree_3_5_9_r_r_r_l.check (Cache.guardStep 3 5 4 0 tree_3_5_10) = true := by
  decide +kernel

theorem good_tree_3_5_9_r_r_r_r : tree_3_5_9_r_r_r_r.check (Cache.guardStep 3 5 4 0 tree_3_5_10) = true := by
  decide +kernel

theorem good_tree_3_5_9_r_r_r : tree_3_5_9_r_r_r.check (Cache.guardStep 3 5 4 0 tree_3_5_10) = true := by
  exact Cache.check_node (by decide +kernel) good_tree_3_5_9_r_r_r_l good_tree_3_5_9_r_r_r_r

theorem good_tree_3_5_9_r_r : tree_3_5_9_r_r.check (Cache.guardStep 3 5 4 0 tree_3_5_10) = true := by
  exact Cache.check_node (by decide +kernel) good_tree_3_5_9_r_r_l good_tree_3_5_9_r_r_r

theorem good_tree_3_5_9_r : tree_3_5_9_r.check (Cache.guardStep 3 5 4 0 tree_3_5_10) = true := by
  exact Cache.check_node (by decide +kernel) good_tree_3_5_9_r_l good_tree_3_5_9_r_r

theorem good_tree_3_5_9 : tree_3_5_9.check (Cache.guardStep 3 5 4 0 tree_3_5_10) = true := by
  exact Cache.check_node (by decide +kernel) good_tree_3_5_9_l good_tree_3_5_9_r

theorem good_tree_3_5_8_l_l_l : tree_3_5_8_l_l_l.check (Cache.guardStep 3 5 3 2 tree_3_5_9) = true := by
  decide +kernel

theorem good_tree_3_5_8_l_l_r : tree_3_5_8_l_l_r.check (Cache.guardStep 3 5 3 2 tree_3_5_9) = true := by
  decide +kernel

theorem good_tree_3_5_8_l_l : tree_3_5_8_l_l.check (Cache.guardStep 3 5 3 2 tree_3_5_9) = true := by
  exact Cache.check_node (by decide +kernel) good_tree_3_5_8_l_l_l good_tree_3_5_8_l_l_r

theorem good_tree_3_5_8_l_r_l : tree_3_5_8_l_r_l.check (Cache.guardStep 3 5 3 2 tree_3_5_9) = true := by
  decide +kernel

theorem good_tree_3_5_8_l_r_r : tree_3_5_8_l_r_r.check (Cache.guardStep 3 5 3 2 tree_3_5_9) = true := by
  decide +kernel

theorem good_tree_3_5_8_l_r : tree_3_5_8_l_r.check (Cache.guardStep 3 5 3 2 tree_3_5_9) = true := by
  exact Cache.check_node (by decide +kernel) good_tree_3_5_8_l_r_l good_tree_3_5_8_l_r_r

theorem good_tree_3_5_8_l : tree_3_5_8_l.check (Cache.guardStep 3 5 3 2 tree_3_5_9) = true := by
  exact Cache.check_node (by decide +kernel) good_tree_3_5_8_l_l good_tree_3_5_8_l_r

theorem good_tree_3_5_8_r_l_l : tree_3_5_8_r_l_l.check (Cache.guardStep 3 5 3 2 tree_3_5_9) = true := by
  decide +kernel

theorem good_tree_3_5_8_r_l_r : tree_3_5_8_r_l_r.check (Cache.guardStep 3 5 3 2 tree_3_5_9) = true := by
  decide +kernel

theorem good_tree_3_5_8_r_l : tree_3_5_8_r_l.check (Cache.guardStep 3 5 3 2 tree_3_5_9) = true := by
  exact Cache.check_node (by decide +kernel) good_tree_3_5_8_r_l_l good_tree_3_5_8_r_l_r

theorem good_tree_3_5_8_r_r_l : tree_3_5_8_r_r_l.check (Cache.guardStep 3 5 3 2 tree_3_5_9) = true := by
  decide +kernel

theorem good_tree_3_5_8_r_r_r : tree_3_5_8_r_r_r.check (Cache.guardStep 3 5 3 2 tree_3_5_9) = true := by
  decide +kernel

theorem good_tree_3_5_8_r_r : tree_3_5_8_r_r.check (Cache.guardStep 3 5 3 2 tree_3_5_9) = true := by
  exact Cache.check_node (by decide +kernel) good_tree_3_5_8_r_r_l good_tree_3_5_8_r_r_r

theorem good_tree_3_5_8_r : tree_3_5_8_r.check (Cache.guardStep 3 5 3 2 tree_3_5_9) = true := by
  exact Cache.check_node (by decide +kernel) good_tree_3_5_8_r_l good_tree_3_5_8_r_r

theorem good_tree_3_5_8 : tree_3_5_8.check (Cache.guardStep 3 5 3 2 tree_3_5_9) = true := by
  exact Cache.check_node (by decide +kernel) good_tree_3_5_8_l good_tree_3_5_8_r

theorem good_tree_3_5_7_l_l_l : tree_3_5_7_l_l_l.check (Cache.guardStep 3 5 3 1 tree_3_5_8) = true := by
  decide +kernel

theorem good_tree_3_5_7_l_l_r : tree_3_5_7_l_l_r.check (Cache.guardStep 3 5 3 1 tree_3_5_8) = true := by
  decide +kernel

theorem good_tree_3_5_7_l_l : tree_3_5_7_l_l.check (Cache.guardStep 3 5 3 1 tree_3_5_8) = true := by
  exact Cache.check_node (by decide +kernel) good_tree_3_5_7_l_l_l good_tree_3_5_7_l_l_r

theorem good_tree_3_5_7_l_r_l : tree_3_5_7_l_r_l.check (Cache.guardStep 3 5 3 1 tree_3_5_8) = true := by
  decide +kernel

theorem good_tree_3_5_7_l_r_r : tree_3_5_7_l_r_r.check (Cache.guardStep 3 5 3 1 tree_3_5_8) = true := by
  decide +kernel

theorem good_tree_3_5_7_l_r : tree_3_5_7_l_r.check (Cache.guardStep 3 5 3 1 tree_3_5_8) = true := by
  exact Cache.check_node (by decide +kernel) good_tree_3_5_7_l_r_l good_tree_3_5_7_l_r_r

theorem good_tree_3_5_7_l : tree_3_5_7_l.check (Cache.guardStep 3 5 3 1 tree_3_5_8) = true := by
  exact Cache.check_node (by decide +kernel) good_tree_3_5_7_l_l good_tree_3_5_7_l_r

theorem good_tree_3_5_7_r_l_l : tree_3_5_7_r_l_l.check (Cache.guardStep 3 5 3 1 tree_3_5_8) = true := by
  decide +kernel

theorem good_tree_3_5_7_r_l_r : tree_3_5_7_r_l_r.check (Cache.guardStep 3 5 3 1 tree_3_5_8) = true := by
  decide +kernel

theorem good_tree_3_5_7_r_l : tree_3_5_7_r_l.check (Cache.guardStep 3 5 3 1 tree_3_5_8) = true := by
  exact Cache.check_node (by decide +kernel) good_tree_3_5_7_r_l_l good_tree_3_5_7_r_l_r

theorem good_tree_3_5_7_r_r_l : tree_3_5_7_r_r_l.check (Cache.guardStep 3 5 3 1 tree_3_5_8) = true := by
  decide +kernel

theorem good_tree_3_5_7_r_r_r : tree_3_5_7_r_r_r.check (Cache.guardStep 3 5 3 1 tree_3_5_8) = true := by
  decide +kernel

theorem good_tree_3_5_7_r_r : tree_3_5_7_r_r.check (Cache.guardStep 3 5 3 1 tree_3_5_8) = true := by
  exact Cache.check_node (by decide +kernel) good_tree_3_5_7_r_r_l good_tree_3_5_7_r_r_r

theorem good_tree_3_5_7_r : tree_3_5_7_r.check (Cache.guardStep 3 5 3 1 tree_3_5_8) = true := by
  exact Cache.check_node (by decide +kernel) good_tree_3_5_7_r_l good_tree_3_5_7_r_r

theorem good_tree_3_5_7 : tree_3_5_7.check (Cache.guardStep 3 5 3 1 tree_3_5_8) = true := by
  exact Cache.check_node (by decide +kernel) good_tree_3_5_7_l good_tree_3_5_7_r

theorem good_tree_3_5_6_l_l : tree_3_5_6_l_l.check (Cache.guardStep 3 5 3 0 tree_3_5_7) = true := by
  decide +kernel

theorem good_tree_3_5_6_l_r : tree_3_5_6_l_r.check (Cache.guardStep 3 5 3 0 tree_3_5_7) = true := by
  decide +kernel

theorem good_tree_3_5_6_l : tree_3_5_6_l.check (Cache.guardStep 3 5 3 0 tree_3_5_7) = true := by
  exact Cache.check_node (by decide +kernel) good_tree_3_5_6_l_l good_tree_3_5_6_l_r

theorem good_tree_3_5_6_r_l : tree_3_5_6_r_l.check (Cache.guardStep 3 5 3 0 tree_3_5_7) = true := by
  decide +kernel

theorem good_tree_3_5_6_r_r : tree_3_5_6_r_r.check (Cache.guardStep 3 5 3 0 tree_3_5_7) = true := by
  decide +kernel

theorem good_tree_3_5_6_r : tree_3_5_6_r.check (Cache.guardStep 3 5 3 0 tree_3_5_7) = true := by
  exact Cache.check_node (by decide +kernel) good_tree_3_5_6_r_l good_tree_3_5_6_r_r

theorem good_tree_3_5_6 : tree_3_5_6.check (Cache.guardStep 3 5 3 0 tree_3_5_7) = true := by
  exact Cache.check_node (by decide +kernel) good_tree_3_5_6_l good_tree_3_5_6_r

theorem good_tree_3_5_5_l_l : tree_3_5_5_l_l.check (Cache.guardStep 3 5 2 2 tree_3_5_6) = true := by
  decide +kernel

theorem good_tree_3_5_5_l_r : tree_3_5_5_l_r.check (Cache.guardStep 3 5 2 2 tree_3_5_6) = true := by
  decide +kernel

theorem good_tree_3_5_5_l : tree_3_5_5_l.check (Cache.guardStep 3 5 2 2 tree_3_5_6) = true := by
  exact Cache.check_node (by decide +kernel) good_tree_3_5_5_l_l good_tree_3_5_5_l_r

theorem good_tree_3_5_5_r_l : tree_3_5_5_r_l.check (Cache.guardStep 3 5 2 2 tree_3_5_6) = true := by
  decide +kernel

theorem good_tree_3_5_5_r_r : tree_3_5_5_r_r.check (Cache.guardStep 3 5 2 2 tree_3_5_6) = true := by
  decide +kernel

theorem good_tree_3_5_5_r : tree_3_5_5_r.check (Cache.guardStep 3 5 2 2 tree_3_5_6) = true := by
  exact Cache.check_node (by decide +kernel) good_tree_3_5_5_r_l good_tree_3_5_5_r_r

theorem good_tree_3_5_5 : tree_3_5_5.check (Cache.guardStep 3 5 2 2 tree_3_5_6) = true := by
  exact Cache.check_node (by decide +kernel) good_tree_3_5_5_l good_tree_3_5_5_r

theorem good_tree_3_5_4_l : tree_3_5_4_l.check (Cache.guardStep 3 5 2 1 tree_3_5_5) = true := by
  decide +kernel

theorem good_tree_3_5_4_r : tree_3_5_4_r.check (Cache.guardStep 3 5 2 1 tree_3_5_5) = true := by
  decide +kernel

theorem good_tree_3_5_4 : tree_3_5_4.check (Cache.guardStep 3 5 2 1 tree_3_5_5) = true := by
  exact Cache.check_node (by decide +kernel) good_tree_3_5_4_l good_tree_3_5_4_r

theorem good_tree_3_5_3_l : tree_3_5_3_l.check (Cache.guardStep 3 5 2 0 tree_3_5_4) = true := by
  decide +kernel

theorem good_tree_3_5_3_r : tree_3_5_3_r.check (Cache.guardStep 3 5 2 0 tree_3_5_4) = true := by
  decide +kernel

theorem good_tree_3_5_3 : tree_3_5_3.check (Cache.guardStep 3 5 2 0 tree_3_5_4) = true := by
  exact Cache.check_node (by decide +kernel) good_tree_3_5_3_l good_tree_3_5_3_r

theorem good_tree_3_5_2 : tree_3_5_2.check (Cache.guardStep 3 5 1 2 tree_3_5_3) = true := by
  decide +kernel

theorem good_tree_3_5_1 : tree_3_5_1.check (Cache.guardStep 3 5 1 1 tree_3_5_2) = true := by
  decide +kernel

theorem good_tree_3_5_0 : tree_3_5_0.check (Cache.guardStep 3 5 1 0 tree_3_5_1) = true := by
  decide +kernel

end A002956.Transfer
