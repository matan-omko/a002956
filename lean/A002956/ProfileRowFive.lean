import A002956.ProfileRowPacked

namespace A002956.ProfileRow
open Transfer
set_option maxHeartbeats 4000000
set_option maxRecDepth 15000

private def xr52_ := 1
private def lr52_0 := ((List.finRange 2).product (List.finRange 5)).drop 0
private def lr52_1 := ((List.finRange 2).product (List.finRange 5)).drop 1
private def lr52_2 := ((List.finRange 2).product (List.finRange 5)).drop 2
private def lr52_3 := ((List.finRange 2).product (List.finRange 5)).drop 3
private def lr52_4 := ((List.finRange 2).product (List.finRange 5)).drop 4
private def lr52_5 := ((List.finRange 2).product (List.finRange 5)).drop 5
private def lr52_6 := ((List.finRange 2).product (List.finRange 5)).drop 6
private def lr52_7 := ((List.finRange 2).product (List.finRange 5)).drop 7
private def lr52_8 := ((List.finRange 2).product (List.finRange 5)).drop 8
private def lr52_9 := ((List.finRange 2).product (List.finRange 5)).drop 9
private def lr52_10 := ((List.finRange 2).product (List.finRange 5)).drop 10
private def vr52_ : List ℤ := [500,-1605,-675,7615,-4755,-13775,16775,10445,-23785,400,17440,-6400,-6100,4240,400,-920,200,0,0]
private def xr52_0 := (stepBits 5 2 1 0)^[0] xr52_
private def vr52_0 : List ℤ := [500,-1284,-1272,5984,-756,-11464,6436,11400,-10120,-5796,7844,872,-3160,448,528,-160,0,0]
private def xr52_00 := (stepBits 5 2 1 1)^[0] xr52_0
private def vr52_00 : List ℤ := [500,-963,-1689,4334,1764,-8221,309,8458,-2176,-5004,1940,1620,-768,-224,120,0,0]
private def xr52_000 := (stepBits 5 2 1 2)^[0] xr52_00
private def vr52_000 : List ℤ := [500,-642,-1926,2738,3050,-4898,-2498,4686,1070,-2508,-204,704,8,-80,0]
private def xr52_0000 := (stepBits 5 2 1 3)^[0] xr52_000
private def vr52_0000 : List ℤ := [500,-321,-1983,1269,3343,-2052,-3040,1696,1540,-712,-400,120,40]
private theorem hr52_0000 : runBits 5 2 (ledgerBits 5 2) lr52_4 xr52_0000 = vr52_0000 := by
  decide +kernel
private def xr52_0001 := (stepBits 5 2 1 3)^[1] xr52_000
private def vr52_0001 : List ℤ := [179,-141,-614,499,894,-742,-697,584,286,-240,-48,40,0]
private theorem hr52_0001 : runBits 5 2 (ledgerBits 5 2) lr52_4 xr52_0001 = vr52_0001 := by
  decide +kernel
private def xr52_0002 := (stepBits 5 2 1 3)^[2] xr52_000
private def vr52_0002 : List ℤ := [56,-41,-137,102,126,-95,-55,42,10,-8,0,0,0]
private theorem hr52_0002 : runBits 5 2 (ledgerBits 5 2) lr52_4 xr52_0002 = vr52_0002 := by
  decide +kernel
private theorem hr52_000 : runBits 5 2 (ledgerBits 5 2) lr52_3 xr52_000 = vr52_000 := by
  refine certify_packed (g:=5) (b:=2) (⟨0,by decide⟩,⟨3,by decide⟩) lr52_4
    xr52_000 2 [vr52_0000,vr52_0001,vr52_0002] vr52_000 rfl (by decide +kernel) (by decide +kernel) ?_
  intro k hk
  interval_cases k
  · exact hr52_0000
  · exact hr52_0001
  · exact hr52_0002
private def xr52_001 := (stepBits 5 2 1 2)^[1] xr52_00
private def vr52_001 : List ℤ := [179,-282,-530,1041,547,-1611,-112,1312,-220,-556,176,96,-40,0,0]
private def xr52_0010 := (stepBits 5 2 1 3)^[0] xr52_001
private def vr52_0010 : List ℤ := [179,-141,-614,499,894,-742,-697,584,286,-240,-48,40,0]
private theorem hr52_0010 : runBits 5 2 (ledgerBits 5 2) lr52_4 xr52_0010 = vr52_0010 := by
  decide +kernel
private def xr52_0011 := (stepBits 5 2 1 3)^[1] xr52_001
private def vr52_0011 : List ℤ := [38,-34,-95,86,91,-84,-42,40,8,-8,0,0,0]
private theorem hr52_0011 : runBits 5 2 (ledgerBits 5 2) lr52_4 xr52_0011 = vr52_0011 := by
  decide +kernel
private def xr52_0012 := (stepBits 5 2 1 3)^[2] xr52_001
private def vr52_0012 : List ℤ := [15,-11,-29,20,18,-11,-4,2,0,0,0,0,0]
private theorem hr52_0012 : runBits 5 2 (ledgerBits 5 2) lr52_4 xr52_0012 = vr52_0012 := by
  decide +kernel
private theorem hr52_001 : runBits 5 2 (ledgerBits 5 2) lr52_3 xr52_001 = vr52_001 := by
  refine certify_packed (g:=5) (b:=2) (⟨0,by decide⟩,⟨3,by decide⟩) lr52_4
    xr52_001 2 [vr52_0010,vr52_0011,vr52_0012] vr52_001 rfl (by decide +kernel) (by decide +kernel) ?_
  intro k hk
  interval_cases k
  · exact hr52_0010
  · exact hr52_0011
  · exact hr52_0012
private def xr52_002 := (stepBits 5 2 1 2)^[2] xr52_00
private def vr52_002 : List ℤ := [56,-82,-119,221,67,-225,16,106,-28,-20,8,0,0,0,0]
private def xr52_0020 := (stepBits 5 2 1 3)^[0] xr52_002
private def vr52_0020 : List ℤ := [56,-41,-137,102,126,-95,-55,42,10,-8,0,0,0]
private theorem hr52_0020 : runBits 5 2 (ledgerBits 5 2) lr52_4 xr52_0020 = vr52_0020 := by
  decide +kernel
private def xr52_0021 := (stepBits 5 2 1 3)^[1] xr52_002
private def vr52_0021 : List ℤ := [15,-14,-27,25,14,-13,-2,2,0,0,0,0,0]
private theorem hr52_0021 : runBits 5 2 (ledgerBits 5 2) lr52_4 xr52_0021 = vr52_0021 := by
  decide +kernel
private def xr52_0022 := (stepBits 5 2 1 3)^[2] xr52_002
private def vr52_0022 : List ℤ := [6,-5,-9,7,3,-2,0,0,0,0,0,0,0]
private theorem hr52_0022 : runBits 5 2 (ledgerBits 5 2) lr52_4 xr52_0022 = vr52_0022 := by
  decide +kernel
private theorem hr52_002 : runBits 5 2 (ledgerBits 5 2) lr52_3 xr52_002 = vr52_002 := by
  refine certify_packed (g:=5) (b:=2) (⟨0,by decide⟩,⟨3,by decide⟩) lr52_4
    xr52_002 2 [vr52_0020,vr52_0021,vr52_0022] vr52_002 rfl (by decide +kernel) (by decide +kernel) ?_
  intro k hk
  interval_cases k
  · exact hr52_0020
  · exact hr52_0021
  · exact hr52_0022
private theorem hr52_00 : runBits 5 2 (ledgerBits 5 2) lr52_2 xr52_00 = vr52_00 := by
  refine certify_packed (g:=5) (b:=2) (⟨0,by decide⟩,⟨2,by decide⟩) lr52_3
    xr52_00 2 [vr52_000,vr52_001,vr52_002] vr52_00 rfl (by decide +kernel) (by decide +kernel) ?_
  intro k hk
  interval_cases k
  · exact hr52_000
  · exact hr52_001
  · exact hr52_002
private def xr52_01 := (stepBits 5 2 1 1)^[1] xr52_0
private def vr52_01 : List ℤ := [179,-423,-339,1546,-268,-2271,1305,1610,-1479,-446,746,-56,-144,40,0,0]
private def xr52_010 := (stepBits 5 2 1 2)^[0] xr52_01
private def vr52_010 : List ℤ := [179,-282,-530,1038,549,-1606,-116,1310,-218,-556,176,96,-40,0,0]
private def xr52_0100 := (stepBits 5 2 1 3)^[0] xr52_010
private def vr52_0100 : List ℤ := [179,-141,-614,499,894,-742,-697,584,286,-240,-48,40,0]
private theorem hr52_0100 : runBits 5 2 (ledgerBits 5 2) lr52_4 xr52_0100 = vr52_0100 := by
  decide +kernel
private def xr52_0101 := (stepBits 5 2 1 3)^[1] xr52_010
private def vr52_0101 : List ℤ := [38,-34,-95,86,91,-84,-42,40,8,-8,0,0,0]
private theorem hr52_0101 : runBits 5 2 (ledgerBits 5 2) lr52_4 xr52_0101 = vr52_0101 := by
  decide +kernel
private def xr52_0102 := (stepBits 5 2 1 3)^[2] xr52_010
private def vr52_0102 : List ℤ := [15,-14,-27,25,14,-13,-2,2,0,0,0,0,0]
private theorem hr52_0102 : runBits 5 2 (ledgerBits 5 2) lr52_4 xr52_0102 = vr52_0102 := by
  decide +kernel
private theorem hr52_010 : runBits 5 2 (ledgerBits 5 2) lr52_3 xr52_010 = vr52_010 := by
  refine certify_packed (g:=5) (b:=2) (⟨0,by decide⟩,⟨3,by decide⟩) lr52_4
    xr52_010 2 [vr52_0100,vr52_0101,vr52_0102] vr52_010 rfl (by decide +kernel) (by decide +kernel) ?_
  intro k hk
  interval_cases k
  · exact hr52_0100
  · exact hr52_0101
  · exact hr52_0102
private def xr52_011 := (stepBits 5 2 1 2)^[1] xr52_01
private def vr52_011 : List ℤ := [38,-68,-65,175,11,-173,40,82,-32,-16,8,0,0,0]
private def xr52_0110 := (stepBits 5 2 1 3)^[0] xr52_011
private def vr52_0110 : List ℤ := [38,-34,-92,86,86,-84,-40,40,8,-8,0,0,0]
private theorem hr52_0110 : runBits 5 2 (ledgerBits 5 2) lr52_4 xr52_0110 = vr52_0110 := by
  decide +kernel
private def xr52_0111 := (stepBits 5 2 1 3)^[1] xr52_011
private def vr52_0111 : List ℤ := [4,-4,-6,6,2,-2,0,0,0,0,0,0]
private theorem hr52_0111 : runBits 5 2 (ledgerBits 5 2) lr52_4 xr52_0111 = vr52_0111 := by
  decide +kernel
private def xr52_0112 := (stepBits 5 2 1 3)^[2] xr52_011
private def vr52_0112 : List ℤ := [1,-1,-1,1,0,0,0,0,0,0,0,0]
private theorem hr52_0112 : runBits 5 2 (ledgerBits 5 2) lr52_4 xr52_0112 = vr52_0112 := by
  decide +kernel
private theorem hr52_011 : runBits 5 2 (ledgerBits 5 2) lr52_3 xr52_011 = vr52_011 := by
  refine certify_packed (g:=5) (b:=2) (⟨0,by decide⟩,⟨3,by decide⟩) lr52_4
    xr52_011 2 [vr52_0110,vr52_0111,vr52_0112] vr52_011 rfl (by decide +kernel) (by decide +kernel) ?_
  intro k hk
  interval_cases k
  · exact hr52_0110
  · exact hr52_0111
  · exact hr52_0112
private def xr52_012 := (stepBits 5 2 1 2)^[2] xr52_01
private def vr52_012 : List ℤ := [15,-25,-19,48,-1,-29,7,6,-2,0,0,0,0,0]
private theorem hr52_012 : runBits 5 2 (ledgerBits 5 2) lr52_3 xr52_012 = vr52_012 := by
  decide +kernel
private theorem hr52_01 : runBits 5 2 (ledgerBits 5 2) lr52_2 xr52_01 = vr52_01 := by
  refine certify_packed (g:=5) (b:=2) (⟨0,by decide⟩,⟨2,by decide⟩) lr52_3
    xr52_01 2 [vr52_010,vr52_011,vr52_012] vr52_01 rfl (by decide +kernel) (by decide +kernel) ?_
  intro k hk
  interval_cases k
  · exact hr52_010
  · exact hr52_011
  · exact hr52_012
private def xr52_02 := (stepBits 5 2 1 1)^[2] xr52_0
private def vr52_02 : List ℤ := [56,-123,-71,335,-91,-325,209,121,-133,0,30,-8,0,0,0,0]
private def xr52_020 := (stepBits 5 2 1 2)^[0] xr52_02
private def vr52_020 : List ℤ := [56,-82,-116,216,64,-216,14,102,-26,-20,8,0,0,0,0]
private def xr52_0200 := (stepBits 5 2 1 3)^[0] xr52_020
private def vr52_0200 : List ℤ := [56,-41,-137,102,126,-95,-55,42,10,-8,0,0,0]
private theorem hr52_0200 : runBits 5 2 (ledgerBits 5 2) lr52_4 xr52_0200 = vr52_0200 := by
  decide +kernel
private def xr52_0201 := (stepBits 5 2 1 3)^[1] xr52_020
private def vr52_0201 : List ℤ := [15,-11,-29,20,18,-11,-4,2,0,0,0,0,0]
private theorem hr52_0201 : runBits 5 2 (ledgerBits 5 2) lr52_4 xr52_0201 = vr52_0201 := by
  decide +kernel
private def xr52_0202 := (stepBits 5 2 1 3)^[2] xr52_020
private def vr52_0202 : List ℤ := [6,-5,-9,7,3,-2,0,0,0,0,0,0,0]
private theorem hr52_0202 : runBits 5 2 (ledgerBits 5 2) lr52_4 xr52_0202 = vr52_0202 := by
  decide +kernel
private theorem hr52_020 : runBits 5 2 (ledgerBits 5 2) lr52_3 xr52_020 = vr52_020 := by
  refine certify_packed (g:=5) (b:=2) (⟨0,by decide⟩,⟨3,by decide⟩) lr52_4
    xr52_020 2 [vr52_0200,vr52_0201,vr52_0202] vr52_020 rfl (by decide +kernel) (by decide +kernel) ?_
  intro k hk
  interval_cases k
  · exact hr52_0200
  · exact hr52_0201
  · exact hr52_0202
private def xr52_021 := (stepBits 5 2 1 2)^[1] xr52_02
private def vr52_021 : List ℤ := [15,-28,-14,51,-10,-27,11,4,-2,0,0,0,0,0]
private theorem hr52_021 : runBits 5 2 (ledgerBits 5 2) lr52_3 xr52_021 = vr52_021 := by
  decide +kernel
private def xr52_022 := (stepBits 5 2 1 2)^[2] xr52_02
private def vr52_022 : List ℤ := [6,-11,-4,16,-4,-5,2,0,0,0,0,0,0,0]
private theorem hr52_022 : runBits 5 2 (ledgerBits 5 2) lr52_3 xr52_022 = vr52_022 := by
  decide +kernel
private theorem hr52_02 : runBits 5 2 (ledgerBits 5 2) lr52_2 xr52_02 = vr52_02 := by
  refine certify_packed (g:=5) (b:=2) (⟨0,by decide⟩,⟨2,by decide⟩) lr52_3
    xr52_02 2 [vr52_020,vr52_021,vr52_022] vr52_02 rfl (by decide +kernel) (by decide +kernel) ?_
  intro k hk
  interval_cases k
  · exact hr52_020
  · exact hr52_021
  · exact hr52_022
private theorem hr52_0 : runBits 5 2 (ledgerBits 5 2) lr52_1 xr52_0 = vr52_0 := by
  refine certify_packed (g:=5) (b:=2) (⟨0,by decide⟩,⟨1,by decide⟩) lr52_2
    xr52_0 2 [vr52_00,vr52_01,vr52_02] vr52_0 rfl (by decide +kernel) (by decide +kernel) ?_
  intro k hk
  interval_cases k
  · exact hr52_00
  · exact hr52_01
  · exact hr52_02
private def xr52_1 := (stepBits 5 2 1 0)^[1] xr52_
private def vr52_1 : List ℤ := [179,-564,-41,1940,-1559,-2328,3481,684,-3216,868,1316,-792,-120,192,-40,0,0]
private def xr52_10 := (stepBits 5 2 1 1)^[0] xr52_1
private def vr52_10 : List ℤ := [179,-423,-339,1546,-268,-2271,1305,1610,-1479,-446,746,-56,-144,40,0,0]
private def xr52_100 := (stepBits 5 2 1 2)^[0] xr52_10
private def vr52_100 : List ℤ := [179,-282,-530,1041,547,-1611,-112,1312,-220,-556,176,96,-40,0,0]
private def xr52_1000 := (stepBits 5 2 1 3)^[0] xr52_100
private def vr52_1000 : List ℤ := [179,-141,-614,499,894,-742,-697,584,286,-240,-48,40,0]
private theorem hr52_1000 : runBits 5 2 (ledgerBits 5 2) lr52_4 xr52_1000 = vr52_1000 := by
  decide +kernel
private def xr52_1001 := (stepBits 5 2 1 3)^[1] xr52_100
private def vr52_1001 : List ℤ := [38,-34,-92,86,86,-84,-40,40,8,-8,0,0,0]
private theorem hr52_1001 : runBits 5 2 (ledgerBits 5 2) lr52_4 xr52_1001 = vr52_1001 := by
  decide +kernel
private def xr52_1002 := (stepBits 5 2 1 3)^[2] xr52_100
private def vr52_1002 : List ℤ := [15,-14,-26,25,13,-13,-2,2,0,0,0,0,0]
private theorem hr52_1002 : runBits 5 2 (ledgerBits 5 2) lr52_4 xr52_1002 = vr52_1002 := by
  decide +kernel
private theorem hr52_100 : runBits 5 2 (ledgerBits 5 2) lr52_3 xr52_100 = vr52_100 := by
  refine certify_packed (g:=5) (b:=2) (⟨0,by decide⟩,⟨3,by decide⟩) lr52_4
    xr52_100 2 [vr52_1000,vr52_1001,vr52_1002] vr52_100 rfl (by decide +kernel) (by decide +kernel) ?_
  intro k hk
  interval_cases k
  · exact hr52_1000
  · exact hr52_1001
  · exact hr52_1002
private def xr52_101 := (stepBits 5 2 1 2)^[1] xr52_10
private def vr52_101 : List ℤ := [38,-68,-68,178,16,-178,38,84,-32,-16,8,0,0,0]
private def xr52_1010 := (stepBits 5 2 1 3)^[0] xr52_101
private def vr52_1010 : List ℤ := [38,-34,-95,86,91,-84,-42,40,8,-8,0,0,0]
private theorem hr52_1010 : runBits 5 2 (ledgerBits 5 2) lr52_4 xr52_1010 = vr52_1010 := by
  decide +kernel
private def xr52_1011 := (stepBits 5 2 1 3)^[1] xr52_101
private def vr52_1011 : List ℤ := [4,-4,-6,6,2,-2,0,0,0,0,0,0]
private theorem hr52_1011 : runBits 5 2 (ledgerBits 5 2) lr52_4 xr52_1011 = vr52_1011 := by
  decide +kernel
private def xr52_1012 := (stepBits 5 2 1 3)^[2] xr52_101
private def vr52_1012 : List ℤ := [1,-1,-1,1,0,0,0,0,0,0,0,0]
private theorem hr52_1012 : runBits 5 2 (ledgerBits 5 2) lr52_4 xr52_1012 = vr52_1012 := by
  decide +kernel
private theorem hr52_101 : runBits 5 2 (ledgerBits 5 2) lr52_3 xr52_101 = vr52_101 := by
  refine certify_packed (g:=5) (b:=2) (⟨0,by decide⟩,⟨3,by decide⟩) lr52_4
    xr52_101 2 [vr52_1010,vr52_1011,vr52_1012] vr52_101 rfl (by decide +kernel) (by decide +kernel) ?_
  intro k hk
  interval_cases k
  · exact hr52_1010
  · exact hr52_1011
  · exact hr52_1012
private def xr52_102 := (stepBits 5 2 1 2)^[2] xr52_10
private def vr52_102 : List ℤ := [15,-25,-20,49,0,-30,7,6,-2,0,0,0,0,0]
private theorem hr52_102 : runBits 5 2 (ledgerBits 5 2) lr52_3 xr52_102 = vr52_102 := by
  decide +kernel
private theorem hr52_10 : runBits 5 2 (ledgerBits 5 2) lr52_2 xr52_10 = vr52_10 := by
  refine certify_packed (g:=5) (b:=2) (⟨0,by decide⟩,⟨2,by decide⟩) lr52_3
    xr52_10 2 [vr52_100,vr52_101,vr52_102] vr52_10 rfl (by decide +kernel) (by decide +kernel) ?_
  intro k hk
  interval_cases k
  · exact hr52_100
  · exact hr52_101
  · exact hr52_102
private def xr52_11 := (stepBits 5 2 1 1)^[1] xr52_1
private def vr52_11 : List ℤ := [38,-102,-8,244,-150,-198,212,48,-116,16,24,-8,0,0,0]
private def xr52_110 := (stepBits 5 2 1 2)^[0] xr52_11
private def vr52_110 : List ℤ := [38,-68,-65,175,11,-173,40,82,-32,-16,8,0,0,0]
private theorem hr52_110 : runBits 5 2 (ledgerBits 5 2) lr52_3 xr52_110 = vr52_110 := by
  decide +kernel
private def xr52_111 := (stepBits 5 2 1 2)^[1] xr52_11
private def vr52_111 : List ℤ := [4,-8,-2,12,-4,-4,2,0,0,0,0,0,0]
private theorem hr52_111 : runBits 5 2 (ledgerBits 5 2) lr52_3 xr52_111 = vr52_111 := by
  decide +kernel
private def xr52_112 := (stepBits 5 2 1 2)^[2] xr52_11
private def vr52_112 : List ℤ := [1,-2,0,2,-1,0,0,0,0,0,0,0,0]
private theorem hr52_112 : runBits 5 2 (ledgerBits 5 2) lr52_3 xr52_112 = vr52_112 := by
  decide +kernel
private theorem hr52_11 : runBits 5 2 (ledgerBits 5 2) lr52_2 xr52_11 = vr52_11 := by
  refine certify_packed (g:=5) (b:=2) (⟨0,by decide⟩,⟨2,by decide⟩) lr52_3
    xr52_11 2 [vr52_110,vr52_111,vr52_112] vr52_11 rfl (by decide +kernel) (by decide +kernel) ?_
  intro k hk
  interval_cases k
  · exact hr52_110
  · exact hr52_111
  · exact hr52_112
private def xr52_12 := (stepBits 5 2 1 1)^[2] xr52_1
private def vr52_12 : List ℤ := [15,-39,3,69,-47,-31,37,-1,-8,2,0,0,0,0,0]
private def xr52_120 := (stepBits 5 2 1 2)^[0] xr52_12
private def vr52_120 : List ℤ := [15,-28,-14,51,-10,-27,11,4,-2,0,0,0,0,0]
private theorem hr52_120 : runBits 5 2 (ledgerBits 5 2) lr52_3 xr52_120 = vr52_120 := by
  decide +kernel
private def xr52_121 := (stepBits 5 2 1 2)^[1] xr52_12
private def vr52_121 : List ℤ := [4,-8,-2,12,-4,-4,2,0,0,0,0,0,0]
private theorem hr52_121 : runBits 5 2 (ledgerBits 5 2) lr52_3 xr52_121 = vr52_121 := by
  decide +kernel
private def xr52_122 := (stepBits 5 2 1 2)^[2] xr52_12
private def vr52_122 : List ℤ := [1,-2,0,2,-1,0,0,0,0,0,0,0,0]
private theorem hr52_122 : runBits 5 2 (ledgerBits 5 2) lr52_3 xr52_122 = vr52_122 := by
  decide +kernel
private theorem hr52_12 : runBits 5 2 (ledgerBits 5 2) lr52_2 xr52_12 = vr52_12 := by
  refine certify_packed (g:=5) (b:=2) (⟨0,by decide⟩,⟨2,by decide⟩) lr52_3
    xr52_12 2 [vr52_120,vr52_121,vr52_122] vr52_12 rfl (by decide +kernel) (by decide +kernel) ?_
  intro k hk
  interval_cases k
  · exact hr52_120
  · exact hr52_121
  · exact hr52_122
private theorem hr52_1 : runBits 5 2 (ledgerBits 5 2) lr52_1 xr52_1 = vr52_1 := by
  refine certify_packed (g:=5) (b:=2) (⟨0,by decide⟩,⟨1,by decide⟩) lr52_2
    xr52_1 2 [vr52_10,vr52_11,vr52_12] vr52_1 rfl (by decide +kernel) (by decide +kernel) ?_
  intro k hk
  interval_cases k
  · exact hr52_10
  · exact hr52_11
  · exact hr52_12
private def xr52_2 := (stepBits 5 2 1 0)^[2] xr52_
private def vr52_2 : List ℤ := [56,-164,4,432,-356,-328,532,-24,-284,124,40,-40,8,0,0,0,0]
private def xr52_20 := (stepBits 5 2 1 1)^[0] xr52_2
private def vr52_20 : List ℤ := [56,-123,-71,335,-91,-325,209,121,-133,0,30,-8,0,0,0,0]
private def xr52_200 := (stepBits 5 2 1 2)^[0] xr52_20
private def vr52_200 : List ℤ := [56,-82,-119,221,67,-225,16,106,-28,-20,8,0,0,0,0]
private def xr52_2000 := (stepBits 5 2 1 3)^[0] xr52_200
private def vr52_2000 : List ℤ := [56,-41,-137,102,126,-95,-55,42,10,-8,0,0,0]
private theorem hr52_2000 : runBits 5 2 (ledgerBits 5 2) lr52_4 xr52_2000 = vr52_2000 := by
  decide +kernel
private def xr52_2001 := (stepBits 5 2 1 3)^[1] xr52_200
private def vr52_2001 : List ℤ := [15,-14,-26,25,13,-13,-2,2,0,0,0,0,0]
private theorem hr52_2001 : runBits 5 2 (ledgerBits 5 2) lr52_4 xr52_2001 = vr52_2001 := by
  decide +kernel
private def xr52_2002 := (stepBits 5 2 1 3)^[2] xr52_200
private def vr52_2002 : List ℤ := [6,-6,-8,8,2,-2,0,0,0,0,0,0]
private theorem hr52_2002 : runBits 5 2 (ledgerBits 5 2) lr52_4 xr52_2002 = vr52_2002 := by
  decide +kernel
private theorem hr52_200 : runBits 5 2 (ledgerBits 5 2) lr52_3 xr52_200 = vr52_200 := by
  refine certify_packed (g:=5) (b:=2) (⟨0,by decide⟩,⟨3,by decide⟩) lr52_4
    xr52_200 2 [vr52_2000,vr52_2001,vr52_2002] vr52_200 rfl (by decide +kernel) (by decide +kernel) ?_
  intro k hk
  interval_cases k
  · exact hr52_2000
  · exact hr52_2001
  · exact hr52_2002
private def xr52_201 := (stepBits 5 2 1 2)^[1] xr52_20
private def vr52_201 : List ℤ := [15,-25,-20,49,0,-30,7,6,-2,0,0,0,0,0]
private theorem hr52_201 : runBits 5 2 (ledgerBits 5 2) lr52_3 xr52_201 = vr52_201 := by
  decide +kernel
private def xr52_202 := (stepBits 5 2 1 2)^[2] xr52_20
private def vr52_202 : List ℤ := [6,-10,-6,16,-2,-6,2,0,0,0,0,0,0,0]
private theorem hr52_202 : runBits 5 2 (ledgerBits 5 2) lr52_3 xr52_202 = vr52_202 := by
  decide +kernel
private theorem hr52_20 : runBits 5 2 (ledgerBits 5 2) lr52_2 xr52_20 = vr52_20 := by
  refine certify_packed (g:=5) (b:=2) (⟨0,by decide⟩,⟨2,by decide⟩) lr52_3
    xr52_20 2 [vr52_200,vr52_201,vr52_202] vr52_20 rfl (by decide +kernel) (by decide +kernel) ?_
  intro k hk
  interval_cases k
  · exact hr52_200
  · exact hr52_201
  · exact hr52_202
private def xr52_21 := (stepBits 5 2 1 1)^[1] xr52_2
private def vr52_21 : List ℤ := [15,-39,3,69,-47,-31,37,-1,-8,2,0,0,0,0,0]
private def xr52_210 := (stepBits 5 2 1 2)^[0] xr52_21
private def vr52_210 : List ℤ := [15,-25,-19,48,-1,-29,7,6,-2,0,0,0,0,0]
private theorem hr52_210 : runBits 5 2 (ledgerBits 5 2) lr52_3 xr52_210 = vr52_210 := by
  decide +kernel
private def xr52_211 := (stepBits 5 2 1 2)^[1] xr52_21
private def vr52_211 : List ℤ := [1,-2,0,2,-1,0,0,0,0,0,0,0,0]
private theorem hr52_211 : runBits 5 2 (ledgerBits 5 2) lr52_3 xr52_211 = vr52_211 := by
  decide +kernel
private def xr52_212 := (stepBits 5 2 1 2)^[2] xr52_21
private def vr52_212 : List ℤ := []
private theorem hr52_212 : runBits 5 2 (ledgerBits 5 2) lr52_3 xr52_212 = vr52_212 := by
  decide +kernel
private theorem hr52_21 : runBits 5 2 (ledgerBits 5 2) lr52_2 xr52_21 = vr52_21 := by
  refine certify_packed (g:=5) (b:=2) (⟨0,by decide⟩,⟨2,by decide⟩) lr52_3
    xr52_21 2 [vr52_210,vr52_211,vr52_212] vr52_21 rfl (by decide +kernel) (by decide +kernel) ?_
  intro k hk
  interval_cases k
  · exact hr52_210
  · exact hr52_211
  · exact hr52_212
private def xr52_22 := (stepBits 5 2 1 1)^[2] xr52_2
private def vr52_22 : List ℤ := [6,-16,4,22,-18,-4,8,-2,0,0,0,0,0,0,0]
private theorem hr52_22 : runBits 5 2 (ledgerBits 5 2) lr52_2 xr52_22 = vr52_22 := by
  decide +kernel
private theorem hr52_2 : runBits 5 2 (ledgerBits 5 2) lr52_1 xr52_2 = vr52_2 := by
  refine certify_packed (g:=5) (b:=2) (⟨0,by decide⟩,⟨1,by decide⟩) lr52_2
    xr52_2 2 [vr52_20,vr52_21,vr52_22] vr52_2 rfl (by decide +kernel) (by decide +kernel) ?_
  intro k hk
  interval_cases k
  · exact hr52_20
  · exact hr52_21
  · exact hr52_22
private theorem hr52_ : runBits 5 2 (ledgerBits 5 2) lr52_0 xr52_ = vr52_ := by
  refine certify_packed (g:=5) (b:=2) (⟨0,by decide⟩,⟨0,by decide⟩) lr52_1
    xr52_ 2 [vr52_0,vr52_1,vr52_2] vr52_ rfl (by decide +kernel) (by decide +kernel) ?_
  intro k hk
  interval_cases k
  · exact hr52_0
  · exact hr52_1
  · exact hr52_2

theorem packed_5_2 : packedPoly 5 2 (ledgerBits 5 2) = defectTable 5 2 := hr52_

end A002956.ProfileRow
