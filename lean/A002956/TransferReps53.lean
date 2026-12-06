import A002956.TransferReps53Data
import A002956.LargePairLedgerFast
namespace A002956.Transfer
set_option maxHeartbeats 20000000
set_option maxRecDepth 8192

theorem rep53lllll_fast : rep53lllll.check (Cache.guardBase (ProfileRow.ledgerFast 5 3)) = true := by
  decide +kernel

theorem rep53llllr_fast : rep53llllr.check (Cache.guardBase (ProfileRow.ledgerFast 5 3)) = true := by
  decide +kernel

theorem rep53llll_fast : rep53llll.check (Cache.guardBase (ProfileRow.ledgerFast 5 3)) = true := by
  exact Cache.check_node (by decide +kernel) rep53lllll_fast rep53llllr_fast

theorem rep53lllrl_fast : rep53lllrl.check (Cache.guardBase (ProfileRow.ledgerFast 5 3)) = true := by
  decide +kernel

theorem rep53lllrr_fast : rep53lllrr.check (Cache.guardBase (ProfileRow.ledgerFast 5 3)) = true := by
  decide +kernel

theorem rep53lllr_fast : rep53lllr.check (Cache.guardBase (ProfileRow.ledgerFast 5 3)) = true := by
  exact Cache.check_node (by decide +kernel) rep53lllrl_fast rep53lllrr_fast

theorem rep53lll_fast : rep53lll.check (Cache.guardBase (ProfileRow.ledgerFast 5 3)) = true := by
  exact Cache.check_node (by decide +kernel) rep53llll_fast rep53lllr_fast

theorem rep53llrll_fast : rep53llrll.check (Cache.guardBase (ProfileRow.ledgerFast 5 3)) = true := by
  decide +kernel

theorem rep53llrlr_fast : rep53llrlr.check (Cache.guardBase (ProfileRow.ledgerFast 5 3)) = true := by
  decide +kernel

theorem rep53llrl_fast : rep53llrl.check (Cache.guardBase (ProfileRow.ledgerFast 5 3)) = true := by
  exact Cache.check_node (by decide +kernel) rep53llrll_fast rep53llrlr_fast

theorem rep53llrrl_fast : rep53llrrl.check (Cache.guardBase (ProfileRow.ledgerFast 5 3)) = true := by
  decide +kernel

theorem rep53llrrr_fast : rep53llrrr.check (Cache.guardBase (ProfileRow.ledgerFast 5 3)) = true := by
  decide +kernel

theorem rep53llrr_fast : rep53llrr.check (Cache.guardBase (ProfileRow.ledgerFast 5 3)) = true := by
  exact Cache.check_node (by decide +kernel) rep53llrrl_fast rep53llrrr_fast

theorem rep53llr_fast : rep53llr.check (Cache.guardBase (ProfileRow.ledgerFast 5 3)) = true := by
  exact Cache.check_node (by decide +kernel) rep53llrl_fast rep53llrr_fast

theorem rep53ll_fast : rep53ll.check (Cache.guardBase (ProfileRow.ledgerFast 5 3)) = true := by
  exact Cache.check_node (by decide +kernel) rep53lll_fast rep53llr_fast

theorem rep53lrlll_fast : rep53lrlll.check (Cache.guardBase (ProfileRow.ledgerFast 5 3)) = true := by
  decide +kernel

theorem rep53lrllr_fast : rep53lrllr.check (Cache.guardBase (ProfileRow.ledgerFast 5 3)) = true := by
  decide +kernel

theorem rep53lrll_fast : rep53lrll.check (Cache.guardBase (ProfileRow.ledgerFast 5 3)) = true := by
  exact Cache.check_node (by decide +kernel) rep53lrlll_fast rep53lrllr_fast

theorem rep53lrlrl_fast : rep53lrlrl.check (Cache.guardBase (ProfileRow.ledgerFast 5 3)) = true := by
  decide +kernel

theorem rep53lrlrr_fast : rep53lrlrr.check (Cache.guardBase (ProfileRow.ledgerFast 5 3)) = true := by
  decide +kernel

theorem rep53lrlr_fast : rep53lrlr.check (Cache.guardBase (ProfileRow.ledgerFast 5 3)) = true := by
  exact Cache.check_node (by decide +kernel) rep53lrlrl_fast rep53lrlrr_fast

theorem rep53lrl_fast : rep53lrl.check (Cache.guardBase (ProfileRow.ledgerFast 5 3)) = true := by
  exact Cache.check_node (by decide +kernel) rep53lrll_fast rep53lrlr_fast

theorem rep53lrrll_fast : rep53lrrll.check (Cache.guardBase (ProfileRow.ledgerFast 5 3)) = true := by
  decide +kernel

theorem rep53lrrlr_fast : rep53lrrlr.check (Cache.guardBase (ProfileRow.ledgerFast 5 3)) = true := by
  decide +kernel

theorem rep53lrrl_fast : rep53lrrl.check (Cache.guardBase (ProfileRow.ledgerFast 5 3)) = true := by
  exact Cache.check_node (by decide +kernel) rep53lrrll_fast rep53lrrlr_fast

theorem rep53lrrrl_fast : rep53lrrrl.check (Cache.guardBase (ProfileRow.ledgerFast 5 3)) = true := by
  decide +kernel

theorem rep53lrrrr_fast : rep53lrrrr.check (Cache.guardBase (ProfileRow.ledgerFast 5 3)) = true := by
  decide +kernel

theorem rep53lrrr_fast : rep53lrrr.check (Cache.guardBase (ProfileRow.ledgerFast 5 3)) = true := by
  exact Cache.check_node (by decide +kernel) rep53lrrrl_fast rep53lrrrr_fast

theorem rep53lrr_fast : rep53lrr.check (Cache.guardBase (ProfileRow.ledgerFast 5 3)) = true := by
  exact Cache.check_node (by decide +kernel) rep53lrrl_fast rep53lrrr_fast

theorem rep53lr_fast : rep53lr.check (Cache.guardBase (ProfileRow.ledgerFast 5 3)) = true := by
  exact Cache.check_node (by decide +kernel) rep53lrl_fast rep53lrr_fast

theorem rep53l_fast : rep53l.check (Cache.guardBase (ProfileRow.ledgerFast 5 3)) = true := by
  exact Cache.check_node (by decide +kernel) rep53ll_fast rep53lr_fast

theorem rep53rllll_fast : rep53rllll.check (Cache.guardBase (ProfileRow.ledgerFast 5 3)) = true := by
  decide +kernel

theorem rep53rlllr_fast : rep53rlllr.check (Cache.guardBase (ProfileRow.ledgerFast 5 3)) = true := by
  decide +kernel

theorem rep53rlll_fast : rep53rlll.check (Cache.guardBase (ProfileRow.ledgerFast 5 3)) = true := by
  exact Cache.check_node (by decide +kernel) rep53rllll_fast rep53rlllr_fast

theorem rep53rllrl_fast : rep53rllrl.check (Cache.guardBase (ProfileRow.ledgerFast 5 3)) = true := by
  decide +kernel

theorem rep53rllrr_fast : rep53rllrr.check (Cache.guardBase (ProfileRow.ledgerFast 5 3)) = true := by
  decide +kernel

theorem rep53rllr_fast : rep53rllr.check (Cache.guardBase (ProfileRow.ledgerFast 5 3)) = true := by
  exact Cache.check_node (by decide +kernel) rep53rllrl_fast rep53rllrr_fast

theorem rep53rll_fast : rep53rll.check (Cache.guardBase (ProfileRow.ledgerFast 5 3)) = true := by
  exact Cache.check_node (by decide +kernel) rep53rlll_fast rep53rllr_fast

theorem rep53rlrll_fast : rep53rlrll.check (Cache.guardBase (ProfileRow.ledgerFast 5 3)) = true := by
  decide +kernel

theorem rep53rlrlr_fast : rep53rlrlr.check (Cache.guardBase (ProfileRow.ledgerFast 5 3)) = true := by
  decide +kernel

theorem rep53rlrl_fast : rep53rlrl.check (Cache.guardBase (ProfileRow.ledgerFast 5 3)) = true := by
  exact Cache.check_node (by decide +kernel) rep53rlrll_fast rep53rlrlr_fast

theorem rep53rlrrl_fast : rep53rlrrl.check (Cache.guardBase (ProfileRow.ledgerFast 5 3)) = true := by
  decide +kernel

theorem rep53rlrrr_fast : rep53rlrrr.check (Cache.guardBase (ProfileRow.ledgerFast 5 3)) = true := by
  decide +kernel

theorem rep53rlrr_fast : rep53rlrr.check (Cache.guardBase (ProfileRow.ledgerFast 5 3)) = true := by
  exact Cache.check_node (by decide +kernel) rep53rlrrl_fast rep53rlrrr_fast

theorem rep53rlr_fast : rep53rlr.check (Cache.guardBase (ProfileRow.ledgerFast 5 3)) = true := by
  exact Cache.check_node (by decide +kernel) rep53rlrl_fast rep53rlrr_fast

theorem rep53rl_fast : rep53rl.check (Cache.guardBase (ProfileRow.ledgerFast 5 3)) = true := by
  exact Cache.check_node (by decide +kernel) rep53rll_fast rep53rlr_fast

theorem rep53rrlll_fast : rep53rrlll.check (Cache.guardBase (ProfileRow.ledgerFast 5 3)) = true := by
  decide +kernel

theorem rep53rrllr_fast : rep53rrllr.check (Cache.guardBase (ProfileRow.ledgerFast 5 3)) = true := by
  decide +kernel

theorem rep53rrll_fast : rep53rrll.check (Cache.guardBase (ProfileRow.ledgerFast 5 3)) = true := by
  exact Cache.check_node (by decide +kernel) rep53rrlll_fast rep53rrllr_fast

theorem rep53rrlrl_fast : rep53rrlrl.check (Cache.guardBase (ProfileRow.ledgerFast 5 3)) = true := by
  decide +kernel

theorem rep53rrlrr_fast : rep53rrlrr.check (Cache.guardBase (ProfileRow.ledgerFast 5 3)) = true := by
  decide +kernel

theorem rep53rrlr_fast : rep53rrlr.check (Cache.guardBase (ProfileRow.ledgerFast 5 3)) = true := by
  exact Cache.check_node (by decide +kernel) rep53rrlrl_fast rep53rrlrr_fast

theorem rep53rrl_fast : rep53rrl.check (Cache.guardBase (ProfileRow.ledgerFast 5 3)) = true := by
  exact Cache.check_node (by decide +kernel) rep53rrll_fast rep53rrlr_fast

theorem rep53rrrll_fast : rep53rrrll.check (Cache.guardBase (ProfileRow.ledgerFast 5 3)) = true := by
  decide +kernel

theorem rep53rrrlr_fast : rep53rrrlr.check (Cache.guardBase (ProfileRow.ledgerFast 5 3)) = true := by
  decide +kernel

theorem rep53rrrl_fast : rep53rrrl.check (Cache.guardBase (ProfileRow.ledgerFast 5 3)) = true := by
  exact Cache.check_node (by decide +kernel) rep53rrrll_fast rep53rrrlr_fast

theorem rep53rrrrl_fast : rep53rrrrl.check (Cache.guardBase (ProfileRow.ledgerFast 5 3)) = true := by
  decide +kernel

theorem rep53rrrrr_fast : rep53rrrrr.check (Cache.guardBase (ProfileRow.ledgerFast 5 3)) = true := by
  decide +kernel

theorem rep53rrrr_fast : rep53rrrr.check (Cache.guardBase (ProfileRow.ledgerFast 5 3)) = true := by
  exact Cache.check_node (by decide +kernel) rep53rrrrl_fast rep53rrrrr_fast

theorem rep53rrr_fast : rep53rrr.check (Cache.guardBase (ProfileRow.ledgerFast 5 3)) = true := by
  exact Cache.check_node (by decide +kernel) rep53rrrl_fast rep53rrrr_fast

theorem rep53rr_fast : rep53rr.check (Cache.guardBase (ProfileRow.ledgerFast 5 3)) = true := by
  exact Cache.check_node (by decide +kernel) rep53rrl_fast rep53rrr_fast

theorem rep53r_fast : rep53r.check (Cache.guardBase (ProfileRow.ledgerFast 5 3)) = true := by
  exact Cache.check_node (by decide +kernel) rep53rl_fast rep53rr_fast

theorem rep53_fast : rep53.check (Cache.guardBase (ProfileRow.ledgerFast 5 3)) = true := by
  exact Cache.check_node (by decide +kernel) rep53l_fast rep53r_fast

theorem rep53_ok : rep53.check (Cache.guardBase (ProfileRow.ledgerBits 5 3)) = true := by
  rw [show ProfileRow.ledgerBits 5 3 = ProfileRow.ledgerFast 5 3 from
    funext fun x => (ProfileRow.ledgerFast_eq_bits x).symm]
  exact rep53_fast

end A002956.Transfer
