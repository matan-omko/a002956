import A002956.TransferReps35Data
import A002956.LargePairLedgerFast
namespace A002956.Transfer
set_option maxHeartbeats 20000000
set_option maxRecDepth 8192

theorem rep35llllll_fast : rep35llllll.check (Cache.guardBase (ProfileRow.ledgerFast 3 5)) = true := by
  decide +kernel

theorem rep35lllllr_fast : rep35lllllr.check (Cache.guardBase (ProfileRow.ledgerFast 3 5)) = true := by
  decide +kernel

theorem rep35lllll_fast : rep35lllll.check (Cache.guardBase (ProfileRow.ledgerFast 3 5)) = true := by
  exact Cache.check_node (by decide +kernel) rep35llllll_fast rep35lllllr_fast

theorem rep35llllrl_fast : rep35llllrl.check (Cache.guardBase (ProfileRow.ledgerFast 3 5)) = true := by
  decide +kernel

theorem rep35llllrr_fast : rep35llllrr.check (Cache.guardBase (ProfileRow.ledgerFast 3 5)) = true := by
  decide +kernel

theorem rep35llllr_fast : rep35llllr.check (Cache.guardBase (ProfileRow.ledgerFast 3 5)) = true := by
  exact Cache.check_node (by decide +kernel) rep35llllrl_fast rep35llllrr_fast

theorem rep35llll_fast : rep35llll.check (Cache.guardBase (ProfileRow.ledgerFast 3 5)) = true := by
  exact Cache.check_node (by decide +kernel) rep35lllll_fast rep35llllr_fast

theorem rep35lllrll_fast : rep35lllrll.check (Cache.guardBase (ProfileRow.ledgerFast 3 5)) = true := by
  decide +kernel

theorem rep35lllrlr_fast : rep35lllrlr.check (Cache.guardBase (ProfileRow.ledgerFast 3 5)) = true := by
  decide +kernel

theorem rep35lllrl_fast : rep35lllrl.check (Cache.guardBase (ProfileRow.ledgerFast 3 5)) = true := by
  exact Cache.check_node (by decide +kernel) rep35lllrll_fast rep35lllrlr_fast

theorem rep35lllrrl_fast : rep35lllrrl.check (Cache.guardBase (ProfileRow.ledgerFast 3 5)) = true := by
  decide +kernel

theorem rep35lllrrr_fast : rep35lllrrr.check (Cache.guardBase (ProfileRow.ledgerFast 3 5)) = true := by
  decide +kernel

theorem rep35lllrr_fast : rep35lllrr.check (Cache.guardBase (ProfileRow.ledgerFast 3 5)) = true := by
  exact Cache.check_node (by decide +kernel) rep35lllrrl_fast rep35lllrrr_fast

theorem rep35lllr_fast : rep35lllr.check (Cache.guardBase (ProfileRow.ledgerFast 3 5)) = true := by
  exact Cache.check_node (by decide +kernel) rep35lllrl_fast rep35lllrr_fast

theorem rep35lll_fast : rep35lll.check (Cache.guardBase (ProfileRow.ledgerFast 3 5)) = true := by
  exact Cache.check_node (by decide +kernel) rep35llll_fast rep35lllr_fast

theorem rep35llrlll_fast : rep35llrlll.check (Cache.guardBase (ProfileRow.ledgerFast 3 5)) = true := by
  decide +kernel

theorem rep35llrllr_fast : rep35llrllr.check (Cache.guardBase (ProfileRow.ledgerFast 3 5)) = true := by
  decide +kernel

theorem rep35llrll_fast : rep35llrll.check (Cache.guardBase (ProfileRow.ledgerFast 3 5)) = true := by
  exact Cache.check_node (by decide +kernel) rep35llrlll_fast rep35llrllr_fast

theorem rep35llrlrl_fast : rep35llrlrl.check (Cache.guardBase (ProfileRow.ledgerFast 3 5)) = true := by
  decide +kernel

theorem rep35llrlrr_fast : rep35llrlrr.check (Cache.guardBase (ProfileRow.ledgerFast 3 5)) = true := by
  decide +kernel

theorem rep35llrlr_fast : rep35llrlr.check (Cache.guardBase (ProfileRow.ledgerFast 3 5)) = true := by
  exact Cache.check_node (by decide +kernel) rep35llrlrl_fast rep35llrlrr_fast

theorem rep35llrl_fast : rep35llrl.check (Cache.guardBase (ProfileRow.ledgerFast 3 5)) = true := by
  exact Cache.check_node (by decide +kernel) rep35llrll_fast rep35llrlr_fast

theorem rep35llrrll_fast : rep35llrrll.check (Cache.guardBase (ProfileRow.ledgerFast 3 5)) = true := by
  decide +kernel

theorem rep35llrrlr_fast : rep35llrrlr.check (Cache.guardBase (ProfileRow.ledgerFast 3 5)) = true := by
  decide +kernel

theorem rep35llrrl_fast : rep35llrrl.check (Cache.guardBase (ProfileRow.ledgerFast 3 5)) = true := by
  exact Cache.check_node (by decide +kernel) rep35llrrll_fast rep35llrrlr_fast

theorem rep35llrrrl_fast : rep35llrrrl.check (Cache.guardBase (ProfileRow.ledgerFast 3 5)) = true := by
  decide +kernel

theorem rep35llrrrr_fast : rep35llrrrr.check (Cache.guardBase (ProfileRow.ledgerFast 3 5)) = true := by
  decide +kernel

theorem rep35llrrr_fast : rep35llrrr.check (Cache.guardBase (ProfileRow.ledgerFast 3 5)) = true := by
  exact Cache.check_node (by decide +kernel) rep35llrrrl_fast rep35llrrrr_fast

theorem rep35llrr_fast : rep35llrr.check (Cache.guardBase (ProfileRow.ledgerFast 3 5)) = true := by
  exact Cache.check_node (by decide +kernel) rep35llrrl_fast rep35llrrr_fast

theorem rep35llr_fast : rep35llr.check (Cache.guardBase (ProfileRow.ledgerFast 3 5)) = true := by
  exact Cache.check_node (by decide +kernel) rep35llrl_fast rep35llrr_fast

theorem rep35ll_fast : rep35ll.check (Cache.guardBase (ProfileRow.ledgerFast 3 5)) = true := by
  exact Cache.check_node (by decide +kernel) rep35lll_fast rep35llr_fast

theorem rep35lrllll_fast : rep35lrllll.check (Cache.guardBase (ProfileRow.ledgerFast 3 5)) = true := by
  decide +kernel

theorem rep35lrlllr_fast : rep35lrlllr.check (Cache.guardBase (ProfileRow.ledgerFast 3 5)) = true := by
  decide +kernel

theorem rep35lrlll_fast : rep35lrlll.check (Cache.guardBase (ProfileRow.ledgerFast 3 5)) = true := by
  exact Cache.check_node (by decide +kernel) rep35lrllll_fast rep35lrlllr_fast

theorem rep35lrllrl_fast : rep35lrllrl.check (Cache.guardBase (ProfileRow.ledgerFast 3 5)) = true := by
  decide +kernel

theorem rep35lrllrr_fast : rep35lrllrr.check (Cache.guardBase (ProfileRow.ledgerFast 3 5)) = true := by
  decide +kernel

theorem rep35lrllr_fast : rep35lrllr.check (Cache.guardBase (ProfileRow.ledgerFast 3 5)) = true := by
  exact Cache.check_node (by decide +kernel) rep35lrllrl_fast rep35lrllrr_fast

theorem rep35lrll_fast : rep35lrll.check (Cache.guardBase (ProfileRow.ledgerFast 3 5)) = true := by
  exact Cache.check_node (by decide +kernel) rep35lrlll_fast rep35lrllr_fast

theorem rep35lrlrll_fast : rep35lrlrll.check (Cache.guardBase (ProfileRow.ledgerFast 3 5)) = true := by
  decide +kernel

theorem rep35lrlrlr_fast : rep35lrlrlr.check (Cache.guardBase (ProfileRow.ledgerFast 3 5)) = true := by
  decide +kernel

theorem rep35lrlrl_fast : rep35lrlrl.check (Cache.guardBase (ProfileRow.ledgerFast 3 5)) = true := by
  exact Cache.check_node (by decide +kernel) rep35lrlrll_fast rep35lrlrlr_fast

theorem rep35lrlrrl_fast : rep35lrlrrl.check (Cache.guardBase (ProfileRow.ledgerFast 3 5)) = true := by
  decide +kernel

theorem rep35lrlrrr_fast : rep35lrlrrr.check (Cache.guardBase (ProfileRow.ledgerFast 3 5)) = true := by
  decide +kernel

theorem rep35lrlrr_fast : rep35lrlrr.check (Cache.guardBase (ProfileRow.ledgerFast 3 5)) = true := by
  exact Cache.check_node (by decide +kernel) rep35lrlrrl_fast rep35lrlrrr_fast

theorem rep35lrlr_fast : rep35lrlr.check (Cache.guardBase (ProfileRow.ledgerFast 3 5)) = true := by
  exact Cache.check_node (by decide +kernel) rep35lrlrl_fast rep35lrlrr_fast

theorem rep35lrl_fast : rep35lrl.check (Cache.guardBase (ProfileRow.ledgerFast 3 5)) = true := by
  exact Cache.check_node (by decide +kernel) rep35lrll_fast rep35lrlr_fast

theorem rep35lrrlll_fast : rep35lrrlll.check (Cache.guardBase (ProfileRow.ledgerFast 3 5)) = true := by
  decide +kernel

theorem rep35lrrllr_fast : rep35lrrllr.check (Cache.guardBase (ProfileRow.ledgerFast 3 5)) = true := by
  decide +kernel

theorem rep35lrrll_fast : rep35lrrll.check (Cache.guardBase (ProfileRow.ledgerFast 3 5)) = true := by
  exact Cache.check_node (by decide +kernel) rep35lrrlll_fast rep35lrrllr_fast

theorem rep35lrrlrl_fast : rep35lrrlrl.check (Cache.guardBase (ProfileRow.ledgerFast 3 5)) = true := by
  decide +kernel

theorem rep35lrrlrr_fast : rep35lrrlrr.check (Cache.guardBase (ProfileRow.ledgerFast 3 5)) = true := by
  decide +kernel

theorem rep35lrrlr_fast : rep35lrrlr.check (Cache.guardBase (ProfileRow.ledgerFast 3 5)) = true := by
  exact Cache.check_node (by decide +kernel) rep35lrrlrl_fast rep35lrrlrr_fast

theorem rep35lrrl_fast : rep35lrrl.check (Cache.guardBase (ProfileRow.ledgerFast 3 5)) = true := by
  exact Cache.check_node (by decide +kernel) rep35lrrll_fast rep35lrrlr_fast

theorem rep35lrrrll_fast : rep35lrrrll.check (Cache.guardBase (ProfileRow.ledgerFast 3 5)) = true := by
  decide +kernel

theorem rep35lrrrlr_fast : rep35lrrrlr.check (Cache.guardBase (ProfileRow.ledgerFast 3 5)) = true := by
  decide +kernel

theorem rep35lrrrl_fast : rep35lrrrl.check (Cache.guardBase (ProfileRow.ledgerFast 3 5)) = true := by
  exact Cache.check_node (by decide +kernel) rep35lrrrll_fast rep35lrrrlr_fast

theorem rep35lrrrrl_fast : rep35lrrrrl.check (Cache.guardBase (ProfileRow.ledgerFast 3 5)) = true := by
  decide +kernel

theorem rep35lrrrrr_fast : rep35lrrrrr.check (Cache.guardBase (ProfileRow.ledgerFast 3 5)) = true := by
  decide +kernel

theorem rep35lrrrr_fast : rep35lrrrr.check (Cache.guardBase (ProfileRow.ledgerFast 3 5)) = true := by
  exact Cache.check_node (by decide +kernel) rep35lrrrrl_fast rep35lrrrrr_fast

theorem rep35lrrr_fast : rep35lrrr.check (Cache.guardBase (ProfileRow.ledgerFast 3 5)) = true := by
  exact Cache.check_node (by decide +kernel) rep35lrrrl_fast rep35lrrrr_fast

theorem rep35lrr_fast : rep35lrr.check (Cache.guardBase (ProfileRow.ledgerFast 3 5)) = true := by
  exact Cache.check_node (by decide +kernel) rep35lrrl_fast rep35lrrr_fast

theorem rep35lr_fast : rep35lr.check (Cache.guardBase (ProfileRow.ledgerFast 3 5)) = true := by
  exact Cache.check_node (by decide +kernel) rep35lrl_fast rep35lrr_fast

theorem rep35l_fast : rep35l.check (Cache.guardBase (ProfileRow.ledgerFast 3 5)) = true := by
  exact Cache.check_node (by decide +kernel) rep35ll_fast rep35lr_fast

theorem rep35rlllll_fast : rep35rlllll.check (Cache.guardBase (ProfileRow.ledgerFast 3 5)) = true := by
  decide +kernel

theorem rep35rllllr_fast : rep35rllllr.check (Cache.guardBase (ProfileRow.ledgerFast 3 5)) = true := by
  decide +kernel

theorem rep35rllll_fast : rep35rllll.check (Cache.guardBase (ProfileRow.ledgerFast 3 5)) = true := by
  exact Cache.check_node (by decide +kernel) rep35rlllll_fast rep35rllllr_fast

theorem rep35rlllrl_fast : rep35rlllrl.check (Cache.guardBase (ProfileRow.ledgerFast 3 5)) = true := by
  decide +kernel

theorem rep35rlllrr_fast : rep35rlllrr.check (Cache.guardBase (ProfileRow.ledgerFast 3 5)) = true := by
  decide +kernel

theorem rep35rlllr_fast : rep35rlllr.check (Cache.guardBase (ProfileRow.ledgerFast 3 5)) = true := by
  exact Cache.check_node (by decide +kernel) rep35rlllrl_fast rep35rlllrr_fast

theorem rep35rlll_fast : rep35rlll.check (Cache.guardBase (ProfileRow.ledgerFast 3 5)) = true := by
  exact Cache.check_node (by decide +kernel) rep35rllll_fast rep35rlllr_fast

theorem rep35rllrll_fast : rep35rllrll.check (Cache.guardBase (ProfileRow.ledgerFast 3 5)) = true := by
  decide +kernel

theorem rep35rllrlr_fast : rep35rllrlr.check (Cache.guardBase (ProfileRow.ledgerFast 3 5)) = true := by
  decide +kernel

theorem rep35rllrl_fast : rep35rllrl.check (Cache.guardBase (ProfileRow.ledgerFast 3 5)) = true := by
  exact Cache.check_node (by decide +kernel) rep35rllrll_fast rep35rllrlr_fast

theorem rep35rllrrl_fast : rep35rllrrl.check (Cache.guardBase (ProfileRow.ledgerFast 3 5)) = true := by
  decide +kernel

theorem rep35rllrrr_fast : rep35rllrrr.check (Cache.guardBase (ProfileRow.ledgerFast 3 5)) = true := by
  decide +kernel

theorem rep35rllrr_fast : rep35rllrr.check (Cache.guardBase (ProfileRow.ledgerFast 3 5)) = true := by
  exact Cache.check_node (by decide +kernel) rep35rllrrl_fast rep35rllrrr_fast

theorem rep35rllr_fast : rep35rllr.check (Cache.guardBase (ProfileRow.ledgerFast 3 5)) = true := by
  exact Cache.check_node (by decide +kernel) rep35rllrl_fast rep35rllrr_fast

theorem rep35rll_fast : rep35rll.check (Cache.guardBase (ProfileRow.ledgerFast 3 5)) = true := by
  exact Cache.check_node (by decide +kernel) rep35rlll_fast rep35rllr_fast

theorem rep35rlrlll_fast : rep35rlrlll.check (Cache.guardBase (ProfileRow.ledgerFast 3 5)) = true := by
  decide +kernel

theorem rep35rlrllr_fast : rep35rlrllr.check (Cache.guardBase (ProfileRow.ledgerFast 3 5)) = true := by
  decide +kernel

theorem rep35rlrll_fast : rep35rlrll.check (Cache.guardBase (ProfileRow.ledgerFast 3 5)) = true := by
  exact Cache.check_node (by decide +kernel) rep35rlrlll_fast rep35rlrllr_fast

theorem rep35rlrlrl_fast : rep35rlrlrl.check (Cache.guardBase (ProfileRow.ledgerFast 3 5)) = true := by
  decide +kernel

theorem rep35rlrlrr_fast : rep35rlrlrr.check (Cache.guardBase (ProfileRow.ledgerFast 3 5)) = true := by
  decide +kernel

theorem rep35rlrlr_fast : rep35rlrlr.check (Cache.guardBase (ProfileRow.ledgerFast 3 5)) = true := by
  exact Cache.check_node (by decide +kernel) rep35rlrlrl_fast rep35rlrlrr_fast

theorem rep35rlrl_fast : rep35rlrl.check (Cache.guardBase (ProfileRow.ledgerFast 3 5)) = true := by
  exact Cache.check_node (by decide +kernel) rep35rlrll_fast rep35rlrlr_fast

theorem rep35rlrrll_fast : rep35rlrrll.check (Cache.guardBase (ProfileRow.ledgerFast 3 5)) = true := by
  decide +kernel

theorem rep35rlrrlr_fast : rep35rlrrlr.check (Cache.guardBase (ProfileRow.ledgerFast 3 5)) = true := by
  decide +kernel

theorem rep35rlrrl_fast : rep35rlrrl.check (Cache.guardBase (ProfileRow.ledgerFast 3 5)) = true := by
  exact Cache.check_node (by decide +kernel) rep35rlrrll_fast rep35rlrrlr_fast

theorem rep35rlrrrl_fast : rep35rlrrrl.check (Cache.guardBase (ProfileRow.ledgerFast 3 5)) = true := by
  decide +kernel

theorem rep35rlrrrr_fast : rep35rlrrrr.check (Cache.guardBase (ProfileRow.ledgerFast 3 5)) = true := by
  decide +kernel

theorem rep35rlrrr_fast : rep35rlrrr.check (Cache.guardBase (ProfileRow.ledgerFast 3 5)) = true := by
  exact Cache.check_node (by decide +kernel) rep35rlrrrl_fast rep35rlrrrr_fast

theorem rep35rlrr_fast : rep35rlrr.check (Cache.guardBase (ProfileRow.ledgerFast 3 5)) = true := by
  exact Cache.check_node (by decide +kernel) rep35rlrrl_fast rep35rlrrr_fast

theorem rep35rlr_fast : rep35rlr.check (Cache.guardBase (ProfileRow.ledgerFast 3 5)) = true := by
  exact Cache.check_node (by decide +kernel) rep35rlrl_fast rep35rlrr_fast

theorem rep35rl_fast : rep35rl.check (Cache.guardBase (ProfileRow.ledgerFast 3 5)) = true := by
  exact Cache.check_node (by decide +kernel) rep35rll_fast rep35rlr_fast

theorem rep35rrllll_fast : rep35rrllll.check (Cache.guardBase (ProfileRow.ledgerFast 3 5)) = true := by
  decide +kernel

theorem rep35rrlllr_fast : rep35rrlllr.check (Cache.guardBase (ProfileRow.ledgerFast 3 5)) = true := by
  decide +kernel

theorem rep35rrlll_fast : rep35rrlll.check (Cache.guardBase (ProfileRow.ledgerFast 3 5)) = true := by
  exact Cache.check_node (by decide +kernel) rep35rrllll_fast rep35rrlllr_fast

theorem rep35rrllrl_fast : rep35rrllrl.check (Cache.guardBase (ProfileRow.ledgerFast 3 5)) = true := by
  decide +kernel

theorem rep35rrllrr_fast : rep35rrllrr.check (Cache.guardBase (ProfileRow.ledgerFast 3 5)) = true := by
  decide +kernel

theorem rep35rrllr_fast : rep35rrllr.check (Cache.guardBase (ProfileRow.ledgerFast 3 5)) = true := by
  exact Cache.check_node (by decide +kernel) rep35rrllrl_fast rep35rrllrr_fast

theorem rep35rrll_fast : rep35rrll.check (Cache.guardBase (ProfileRow.ledgerFast 3 5)) = true := by
  exact Cache.check_node (by decide +kernel) rep35rrlll_fast rep35rrllr_fast

theorem rep35rrlrll_fast : rep35rrlrll.check (Cache.guardBase (ProfileRow.ledgerFast 3 5)) = true := by
  decide +kernel

theorem rep35rrlrlr_fast : rep35rrlrlr.check (Cache.guardBase (ProfileRow.ledgerFast 3 5)) = true := by
  decide +kernel

theorem rep35rrlrl_fast : rep35rrlrl.check (Cache.guardBase (ProfileRow.ledgerFast 3 5)) = true := by
  exact Cache.check_node (by decide +kernel) rep35rrlrll_fast rep35rrlrlr_fast

theorem rep35rrlrrl_fast : rep35rrlrrl.check (Cache.guardBase (ProfileRow.ledgerFast 3 5)) = true := by
  decide +kernel

theorem rep35rrlrrr_fast : rep35rrlrrr.check (Cache.guardBase (ProfileRow.ledgerFast 3 5)) = true := by
  decide +kernel

theorem rep35rrlrr_fast : rep35rrlrr.check (Cache.guardBase (ProfileRow.ledgerFast 3 5)) = true := by
  exact Cache.check_node (by decide +kernel) rep35rrlrrl_fast rep35rrlrrr_fast

theorem rep35rrlr_fast : rep35rrlr.check (Cache.guardBase (ProfileRow.ledgerFast 3 5)) = true := by
  exact Cache.check_node (by decide +kernel) rep35rrlrl_fast rep35rrlrr_fast

theorem rep35rrl_fast : rep35rrl.check (Cache.guardBase (ProfileRow.ledgerFast 3 5)) = true := by
  exact Cache.check_node (by decide +kernel) rep35rrll_fast rep35rrlr_fast

theorem rep35rrrlll_fast : rep35rrrlll.check (Cache.guardBase (ProfileRow.ledgerFast 3 5)) = true := by
  decide +kernel

theorem rep35rrrllr_fast : rep35rrrllr.check (Cache.guardBase (ProfileRow.ledgerFast 3 5)) = true := by
  decide +kernel

theorem rep35rrrll_fast : rep35rrrll.check (Cache.guardBase (ProfileRow.ledgerFast 3 5)) = true := by
  exact Cache.check_node (by decide +kernel) rep35rrrlll_fast rep35rrrllr_fast

theorem rep35rrrlrl_fast : rep35rrrlrl.check (Cache.guardBase (ProfileRow.ledgerFast 3 5)) = true := by
  decide +kernel

theorem rep35rrrlrr_fast : rep35rrrlrr.check (Cache.guardBase (ProfileRow.ledgerFast 3 5)) = true := by
  decide +kernel

theorem rep35rrrlr_fast : rep35rrrlr.check (Cache.guardBase (ProfileRow.ledgerFast 3 5)) = true := by
  exact Cache.check_node (by decide +kernel) rep35rrrlrl_fast rep35rrrlrr_fast

theorem rep35rrrl_fast : rep35rrrl.check (Cache.guardBase (ProfileRow.ledgerFast 3 5)) = true := by
  exact Cache.check_node (by decide +kernel) rep35rrrll_fast rep35rrrlr_fast

theorem rep35rrrrll_fast : rep35rrrrll.check (Cache.guardBase (ProfileRow.ledgerFast 3 5)) = true := by
  decide +kernel

theorem rep35rrrrlr_fast : rep35rrrrlr.check (Cache.guardBase (ProfileRow.ledgerFast 3 5)) = true := by
  decide +kernel

theorem rep35rrrrl_fast : rep35rrrrl.check (Cache.guardBase (ProfileRow.ledgerFast 3 5)) = true := by
  exact Cache.check_node (by decide +kernel) rep35rrrrll_fast rep35rrrrlr_fast

theorem rep35rrrrrl_fast : rep35rrrrrl.check (Cache.guardBase (ProfileRow.ledgerFast 3 5)) = true := by
  decide +kernel

theorem rep35rrrrrr_fast : rep35rrrrrr.check (Cache.guardBase (ProfileRow.ledgerFast 3 5)) = true := by
  decide +kernel

theorem rep35rrrrr_fast : rep35rrrrr.check (Cache.guardBase (ProfileRow.ledgerFast 3 5)) = true := by
  exact Cache.check_node (by decide +kernel) rep35rrrrrl_fast rep35rrrrrr_fast

theorem rep35rrrr_fast : rep35rrrr.check (Cache.guardBase (ProfileRow.ledgerFast 3 5)) = true := by
  exact Cache.check_node (by decide +kernel) rep35rrrrl_fast rep35rrrrr_fast

theorem rep35rrr_fast : rep35rrr.check (Cache.guardBase (ProfileRow.ledgerFast 3 5)) = true := by
  exact Cache.check_node (by decide +kernel) rep35rrrl_fast rep35rrrr_fast

theorem rep35rr_fast : rep35rr.check (Cache.guardBase (ProfileRow.ledgerFast 3 5)) = true := by
  exact Cache.check_node (by decide +kernel) rep35rrl_fast rep35rrr_fast

theorem rep35r_fast : rep35r.check (Cache.guardBase (ProfileRow.ledgerFast 3 5)) = true := by
  exact Cache.check_node (by decide +kernel) rep35rl_fast rep35rr_fast

theorem rep35_fast : rep35.check (Cache.guardBase (ProfileRow.ledgerFast 3 5)) = true := by
  exact Cache.check_node (by decide +kernel) rep35l_fast rep35r_fast

theorem rep35_ok : rep35.check (Cache.guardBase (ProfileRow.ledgerBits 3 5)) = true := by
  rw [show ProfileRow.ledgerBits 3 5 = ProfileRow.ledgerFast 3 5 from
    funext fun x => (ProfileRow.ledgerFast_eq_bits x).symm]
  exact rep35_fast

end A002956.Transfer
