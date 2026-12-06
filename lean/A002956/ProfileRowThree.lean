import A002956.ProfileRowBranch

namespace A002956.ProfileRow
open Transfer
set_option maxHeartbeats 4000000
set_option maxRecDepth 15000

private def xr33_ := initialBool 3
private def lr33_0 := ((List.finRange 3).product (List.finRange 3)).drop 0
private def lr33_1 := ((List.finRange 3).product (List.finRange 3)).drop 1
private def lr33_2 := ((List.finRange 3).product (List.finRange 3)).drop 2
private def lr33_3 := ((List.finRange 3).product (List.finRange 3)).drop 3
private def lr33_4 := ((List.finRange 3).product (List.finRange 3)).drop 4
private def lr33_5 := ((List.finRange 3).product (List.finRange 3)).drop 5
private def lr33_6 := ((List.finRange 3).product (List.finRange 3)).drop 6
private def lr33_7 := ((List.finRange 3).product (List.finRange 3)).drop 7
private def lr33_8 := ((List.finRange 3).product (List.finRange 3)).drop 8
private def lr33_9 := ((List.finRange 3).product (List.finRange 3)).drop 9
private def vr33_ : List ℤ := [110,-231,-78,87,609,9,-881,-453,540,1015,18,-942,-345,213,591,-16,-246,-84,30,90,-36,0,0]
private def xr33_0 := (stepBool 3 3 1 0)^[0] xr33_
private def vr33_0 : List ℤ := [110,-154,-190,22,528,274,-614,-622,191,726,287,-465,-300,-9,216,80,-48,-26,-24,18,0,0]
private def xr33_00 := (stepBool 3 3 1 1)^[0] xr33_0
private def vr33_00 : List ℤ := [110,-77,-241,-107,400,479,-266,-668,-166,469,435,-156,-258,-76,84,58,-14,0,-6]
private theorem hr33_00 : rowRun 3 3 lr33_2 xr33_00 = vr33_00 := by
  decide +kernel
private def xr33_01 := (stepBool 3 3 1 1)^[1] xr33_0
private def vr33_01 : List ℤ := [33,-16,-92,-31,124,171,-65,-227,-85,133,159,-10,-96,-40,22,26,0,-6,0]
private theorem hr33_01 : rowRun 3 3 lr33_2 xr33_01 = vr33_01 := by
  decide +kernel
private def xr33_02 := (stepBool 3 3 1 1)^[2] xr33_0
private def vr33_02 : List ℤ := [23,-19,-54,-3,81,84,-77,-117,-4,95,61,-46,-44,0,20,6,-6,0,0]
private theorem hr33_02 : rowRun 3 3 lr33_2 xr33_02 = vr33_02 := by
  decide +kernel
private def xr33_03 := (stepBool 3 3 1 1)^[3] xr33_0
private def vr33_03 : List ℤ := [6,-5,-11,0,13,12,-11,-10,1,5,2,-2,0,0,0,0,0,0]
private theorem hr33_03 : rowRun 3 3 lr33_2 xr33_03 = vr33_03 := by
  decide +kernel
private theorem hr33_0 : rowRun 3 3 lr33_1 xr33_0 = vr33_0 := by
  refine certify_branch (g:=3) (b:=3) (⟨0,by decide⟩,⟨1,by decide⟩) lr33_2
    xr33_0 3 [vr33_00,vr33_01,vr33_02,vr33_03] vr33_0 rfl (by decide +kernel) (by decide +kernel) ?_
  intro k hk
  interval_cases k
  · exact hr33_00
  · exact hr33_01
  · exact hr33_02
  · exact hr33_03
private def xr33_1 := (stepBool 3 3 1 0)^[1] xr33_
private def vr33_1 : List ℤ := [33,-32,-102,15,201,144,-236,-327,76,358,146,-218,-206,54,118,24,-42,-18,12,0]
private theorem hr33_1 : rowRun 3 3 lr33_1 xr33_1 = vr33_1 := by
  decide +kernel
private def xr33_2 := (stepBool 3 3 1 0)^[2] xr33_
private def vr33_2 : List ℤ := [23,-38,-42,43,97,16,-166,-65,112,122,-30,-116,-6,48,24,-16,-12,6,0,0]
private theorem hr33_2 : rowRun 3 3 lr33_1 xr33_2 = vr33_2 := by
  decide +kernel
private def xr33_3 := (stepBool 3 3 1 0)^[3] xr33_
private def vr33_3 : List ℤ := [6,-10,-8,10,16,0,-24,-2,12,6,-4,-4,2,0,0,0,0,0,0]
private theorem hr33_3 : rowRun 3 3 lr33_1 xr33_3 = vr33_3 := by
  decide +kernel
private theorem hr33_ : rowRun 3 3 lr33_0 xr33_ = vr33_ := by
  refine certify_branch (g:=3) (b:=3) (⟨0,by decide⟩,⟨0,by decide⟩) lr33_1
    xr33_ 3 [vr33_0,vr33_1,vr33_2,vr33_3] vr33_ rfl (by decide +kernel) (by decide +kernel) ?_
  intro k hk
  interval_cases k
  · exact hr33_0
  · exact hr33_1
  · exact hr33_2
  · exact hr33_3

theorem entry_3_3 : Entry 3 3 := hr33_

end A002956.ProfileRow
