import A002956.ProfileRowPacked

namespace A002956.ProfileRow
open Transfer
set_option maxHeartbeats 4000000
set_option maxRecDepth 15000

private def xr43_ := 1
private def lr43_0 := ((List.finRange 3).product (List.finRange 4)).drop 0
private def lr43_1 := ((List.finRange 3).product (List.finRange 4)).drop 1
private def lr43_2 := ((List.finRange 3).product (List.finRange 4)).drop 2
private def lr43_3 := ((List.finRange 3).product (List.finRange 4)).drop 3
private def lr43_4 := ((List.finRange 3).product (List.finRange 4)).drop 4
private def lr43_5 := ((List.finRange 3).product (List.finRange 4)).drop 5
private def lr43_6 := ((List.finRange 3).product (List.finRange 4)).drop 6
private def lr43_7 := ((List.finRange 3).product (List.finRange 4)).drop 7
private def lr43_8 := ((List.finRange 3).product (List.finRange 4)).drop 8
private def lr43_9 := ((List.finRange 3).product (List.finRange 4)).drop 9
private def lr43_10 := ((List.finRange 3).product (List.finRange 4)).drop 10
private def lr43_11 := ((List.finRange 3).product (List.finRange 4)).drop 11
private def lr43_12 := ((List.finRange 3).product (List.finRange 4)).drop 12
private def vr43_ : List ℤ := [400,-1168,88,1084,2940,-2620,-6496,1028,9284,5640,-8812,-12976,4456,11572,6592,-9472,-8496,2488,5876,2752,-3920,-1664,760,904,176,-576,160,0,0]
private def xr43_0 := (stepBits 4 3 1 0)^[0] xr43_
private def vr43_0 : List ℤ := [400,-876,-579,959,3071,-695,-6119,-2156,6888,7190,-3252,-10678,-1333,6643,6304,-2195,-5260,-998,1700,2130,-352,-842,-204,110,240,-96,0,0]
private def xr43_00 := (stepBits 4 3 1 1)^[0] xr43_0
private def vr43_00 : List ℤ := [400,-584,-1010,396,3042,1232,-4818,-4758,3464,7858,1494,-7822,-4834,2878,5460,824,-2940,-1452,322,936,192,-196,-68,-64,48,0,0]
private def xr43_000 := (stepBits 4 3 1 2)^[0] xr43_00
private def vr43_000 : List ℤ := [400,-292,-1207,-382,2540,2853,-2476,-5947,-768,6335,5376,-3306,-6143,-1169,3688,2642,-932,-1454,-312,424,210,-64,0,-16]
private theorem hr43_000 : runBits 4 3 (ledgerBits 4 3) lr43_3 xr43_000 = vr43_000 := by
  decide +kernel
private def xr43_001 := (stepBits 4 3 1 2)^[1] xr43_00
private def vr43_001 : List ℤ := [108,-56,-381,-90,669,783,-545,-1495,-369,1349,1378,-347,-1390,-586,594,734,36,-362,-166,70,82,0,-16,0]
private theorem hr43_001 : runBits 4 3 (ledgerBits 4 3) lr43_3 xr43_001 = vr43_001 := by
  decide +kernel
private def xr43_002 := (stepBits 4 3 1 2)^[2] xr43_00
private def vr43_002 : List ℤ := [69,-56,-211,-4,397,375,-456,-774,40,875,549,-538,-716,-6,488,248,-176,-170,0,66,16,-16,0,0]
private theorem hr43_002 : runBits 4 3 (ledgerBits 4 3) lr43_3 xr43_002 = vr43_002 := by
  decide +kernel
private def xr43_003 := (stepBits 4 3 1 2)^[3] xr43_00
private def vr43_003 : List ℤ := [21,-16,-47,-4,63,66,-53,-79,-4,54,34,-23,-20,0,8,2,-2,0,0,0,0,0,0,0]
private theorem hr43_003 : runBits 4 3 (ledgerBits 4 3) lr43_3 xr43_003 = vr43_003 := by
  decide +kernel
private theorem hr43_00 : runBits 4 3 (ledgerBits 4 3) lr43_2 xr43_00 = vr43_00 := by
  refine certify_packed (g:=4) (b:=3) (⟨0,by decide⟩,⟨2,by decide⟩) lr43_3
    xr43_00 3 [vr43_000,vr43_001,vr43_002,vr43_003] vr43_00 rfl (by decide +kernel) (by decide +kernel) ?_
  intro k hk
  interval_cases k
  · exact hr43_000
  · exact hr43_001
  · exact hr43_002
  · exact hr43_003
private def xr43_01 := (stepBits 4 3 1 1)^[1] xr43_0
private def vr43_01 : List ℤ := [108,-114,-401,121,921,543,-1332,-1781,699,2607,1014,-2112,-2276,580,2025,696,-996,-862,210,424,76,-134,-48,32,0,0]
private theorem hr43_01 : runBits 4 3 (ledgerBits 4 3) lr43_2 xr43_01 = vr43_01 := by
  decide +kernel
private def xr43_02 := (stepBits 4 3 1 1)^[2] xr43_0
private def vr43_02 : List ℤ := [69,-112,-176,174,448,38,-860,-433,807,971,-284,-1173,-252,743,556,-246,-448,0,176,70,-52,-32,16,0,0]
private theorem hr43_02 : runBits 4 3 (ledgerBits 4 3) lr43_2 xr43_02 = vr43_02 := by
  decide +kernel
private def xr43_03 := (stepBits 4 3 1 1)^[3] xr43_0
private def vr43_03 : List ℤ := [21,-33,-35,35,69,13,-111,-36,67,60,-16,-55,1,20,8,-6,-4,2,0,0,0,0,0,0,0]
private theorem hr43_03 : runBits 4 3 (ledgerBits 4 3) lr43_2 xr43_03 = vr43_03 := by
  decide +kernel
private theorem hr43_0 : runBits 4 3 (ledgerBits 4 3) lr43_1 xr43_0 = vr43_0 := by
  refine certify_packed (g:=4) (b:=3) (⟨0,by decide⟩,⟨1,by decide⟩) lr43_2
    xr43_0 3 [vr43_00,vr43_01,vr43_02,vr43_03] vr43_0 rfl (by decide +kernel) (by decide +kernel) ?_
  intro k hk
  interval_cases k
  · exact hr43_00
  · exact hr43_01
  · exact hr43_02
  · exact hr43_03
private def xr43_1 := (stepBits 4 3 1 0)^[1] xr43_
private def vr43_1 : List ℤ := [108,-170,-408,398,1130,-34,-2290,-1388,2788,3348,-1326,-4580,-1182,3864,2640,-1574,-2618,-60,1572,400,-474,-332,108,128,-48,0,0]
private def xr43_10 := (stepBits 4 3 1 1)^[0] xr43_1
private def vr43_10 : List ℤ := [108,-114,-401,121,921,543,-1332,-1781,699,2607,1014,-2112,-2276,580,2025,696,-996,-862,210,424,76,-134,-48,32,0,0]
private theorem hr43_10 : runBits 4 3 (ledgerBits 4 3) lr43_2 xr43_10 = vr43_10 := by
  decide +kernel
private def xr43_11 := (stepBits 4 3 1 1)^[1] xr43_1
private def vr43_11 : List ℤ := [52,-82,-174,172,442,2,-860,-452,900,1022,-366,-1264,-246,850,572,-296,-472,16,188,64,-52,-32,16,0,0]
private theorem hr43_11 : runBits 4 3 (ledgerBits 4 3) lr43_2 xr43_11 = vr43_11 := by
  decide +kernel
private def xr43_12 := (stepBits 4 3 1 1)^[2] xr43_1
private def vr43_12 : List ℤ := [13,-24,-31,53,61,-33,-125,-5,140,45,-80,-78,30,58,-4,-20,-8,6,4,-2,0,0,0,0]
private theorem hr43_12 : runBits 4 3 (ledgerBits 4 3) lr43_2 xr43_12 = vr43_12 := by
  decide +kernel
private def xr43_13 := (stepBits 4 3 1 1)^[3] xr43_1
private def vr43_13 : List ℤ := [5,-9,-10,17,17,-8,-32,0,29,5,-12,-9,5,4,-2,0,0,0,0,0,0,0,0,0]
private theorem hr43_13 : runBits 4 3 (ledgerBits 4 3) lr43_2 xr43_13 = vr43_13 := by
  decide +kernel
private theorem hr43_1 : runBits 4 3 (ledgerBits 4 3) lr43_1 xr43_1 = vr43_1 := by
  refine certify_packed (g:=4) (b:=3) (⟨0,by decide⟩,⟨1,by decide⟩) lr43_2
    xr43_1 3 [vr43_10,vr43_11,vr43_12,vr43_13] vr43_1 rfl (by decide +kernel) (by decide +kernel) ?_
  intro k hk
  interval_cases k
  · exact hr43_10
  · exact hr43_11
  · exact hr43_12
  · exact hr43_13
private def xr43_2 := (stepBits 4 3 1 0)^[2] xr43_
private def vr43_2 : List ℤ := [69,-168,-97,332,358,-383,-993,320,1341,332,-1329,-1032,912,1103,-147,-864,-224,462,190,-108,-128,22,48,-16,0,0]
private theorem hr43_2 : runBits 4 3 (ledgerBits 4 3) lr43_1 xr43_2 = vr43_2 := by
  decide +kernel
private def xr43_3 := (stepBits 4 3 1 0)^[3] xr43_
private def vr43_3 : List ℤ := [21,-49,-15,66,62,-52,-151,49,133,26,-99,-59,60,33,-13,-20,4,6,-2,0,0,0,0,0,0,0]
private theorem hr43_3 : runBits 4 3 (ledgerBits 4 3) lr43_1 xr43_3 = vr43_3 := by
  decide +kernel
private theorem hr43_ : runBits 4 3 (ledgerBits 4 3) lr43_0 xr43_ = vr43_ := by
  refine certify_packed (g:=4) (b:=3) (⟨0,by decide⟩,⟨0,by decide⟩) lr43_1
    xr43_ 3 [vr43_0,vr43_1,vr43_2,vr43_3] vr43_ rfl (by decide +kernel) (by decide +kernel) ?_
  intro k hk
  interval_cases k
  · exact hr43_0
  · exact hr43_1
  · exact hr43_2
  · exact hr43_3

theorem packed_4_3 : packedPoly 4 3 (ledgerBits 4 3) = defectTable 4 3 := hr43_

end A002956.ProfileRow
