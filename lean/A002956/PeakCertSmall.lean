import A002956.PeakCert

/-! The same checked integer evaluation supplies every requested moment. -/
namespace A002956.Deep
open Transfer.Radix DeepProfile
set_option maxRecDepth 65536
set_option maxHeartbeats 200000000

private def q8 : List ℤ :=
  [22,-15,-21,-4,-4,12,-2,18,-30,35,37,3,-8,-30,1,-40,8,-30,-17,7,28,30,
   16,31,-1,4,-8,-11,-36,-16,-13,-2,8,15,10,-3,20,4,-2,-7,-7,-9,-1,8]

theorem moments8 (j : ℕ) : DeepNewton.coeff (stencil 1 8) j =
    DeepNewton.coeff (descending 8 q8) j :=
  certify (g:=1) (b:=8) q8 (by decide +kernel) j

theorem deg9_8 : DeepNewton.coeff (stencil 1 8) 9 = -25843080 := by
  rw [moments8]
  decide +kernel

theorem deg10_8 : DeepNewton.coeff (stencil 1 8) 10 = 280430496 := by
  rw [moments8]
  decide +kernel

private def q9 : List ℤ :=
  [30,-22,-27,-8,-6,21,0,24,4,-38,49,42,-15,-5,-42,-17,-36,0,16,-44,-2,26,
   40,27,28,17,11,-3,1,-35,-29,-36,-23,1,-4,-10,18,31,27,27,-2,6,-23,-2,
   5,-23,-15,-5,-1,9,11,11,1,-10]

theorem moments9 (j : ℕ) : DeepNewton.coeff (stencil 1 9) j =
    DeepNewton.coeff (descending 9 q9) j :=
  certify (g:=1) (b:=9) q9 (by decide +kernel) j

theorem deg9_9 : DeepNewton.coeff (stencil 1 9) 9 = -157188 := by
  rw [moments9]
  decide +kernel

theorem deg10_9 : DeepNewton.coeff (stencil 1 9) 10 = -251080560 := by
  rw [moments9]
  decide +kernel

private def q10 : List ℤ :=
  [42,-30,-40,-8,-12,31,-3,34,9,7,-61,71,47,-3,6,-93,-11,-69,-1,-3,37,-63,
   24,25,29,99,40,54,-27,-7,-32,0,-81,-27,-60,-66,-16,6,46,52,30,43,59,4,
   34,-3,-32,-43,-28,-55,-4,-6,9,12,-13,32,22,18,1,6,-12,-15,-18,-3,16]

theorem moments10 (j : ℕ) : DeepNewton.coeff (stencil 1 10) j =
    DeepNewton.coeff (descending 10 q10) j :=
  certify (g:=1) (b:=10) q10 (by decide +kernel) j

theorem deg9_10 : DeepNewton.coeff (stencil 1 10) 9 = 2215775 := by
  rw [moments10]
  decide +kernel

theorem deg10_10 : DeepNewton.coeff (stencil 1 10) 10 = 132571560 := by
  rw [moments10]
  decide +kernel

private def q11 : List ℤ :=
  [56,-42,-53,-13,-10,36,4,50,8,10,8,-72,49,73,-7,-52,-80,-13,-72,5,5,6,
   76,-25,-3,6,117,57,24,25,-21,-26,-31,-44,-18,-81,-45,-83,-31,24,-11,55,61,81,
   39,66,63,32,5,-49,-78,-24,-52,-69,-64,-16,-8,27,51,30,73,22,10,-19,18,20,
   -39,-22,-26,-24,-7,-6,17,22,24,1,-20]

theorem moments11 (j : ℕ) : DeepNewton.coeff (stencil 1 11) j =
    DeepNewton.coeff (descending 11 q11) j :=
  certify (g:=1) (b:=11) q11 (by decide +kernel) j

theorem deg9_11 : DeepNewton.coeff (stencil 1 11) 9 = -21780726 := by
  rw [moments11]
  decide +kernel

theorem deg10_11 : DeepNewton.coeff (stencil 1 11) 10 = 320515965 := by
  rw [moments11]
  decide +kernel

private def q12 : List ℤ :=
  [77,-56,-74,-16,-19,54,2,64,9,14,13,22,-202,144,157,-65,3,-158,-7,-156,-10,2,
   39,5,213,-141,-75,155,67,169,13,139,-39,-46,-122,-76,-157,18,-97,-132,-141,-59,52,35,
   140,141,174,121,132,32,61,9,30,-141,-179,-175,-133,-109,-58,-25,22,60,93,62,78,172,
   66,60,2,-32,-80,-58,-97,-30,-34,21,-13,-68,53,33,31,30,34,11,12,-27,-31,-34,
   -5,31]

theorem moments12 (j : ℕ) : DeepNewton.coeff (stencil 1 12) j =
    DeepNewton.coeff (descending 12 q12) j :=
  certify (g:=1) (b:=12) q12 (by decide +kernel) j

theorem deg9_12 : DeepNewton.coeff (stencil 1 12) 9 = -33711552 := by
  rw [moments12]
  decide +kernel

theorem deg10_12 : DeepNewton.coeff (stencil 1 12) 10 = 469809504 := by
  rw [moments12]
  decide +kernel

private def q13 : List ℤ :=
  [101,-77,-96,-23,-20,71,0,94,22,15,15,20,-72,-168,175,67,-25,-26,-167,-19,-152,9,
   76,12,48,133,150,-184,53,26,105,92,46,76,-68,-151,-41,-96,-115,-43,-65,-113,-41,-126,
   -11,57,38,208,177,165,130,200,39,115,-3,-102,-54,-167,-240,-207,-227,-161,-95,-55,35,103,
   148,213,251,120,147,108,40,-10,-46,-103,-80,-225,-162,-75,-87,-47,47,85,62,119,32,48,
   1,31,83,-20,-37,-34,-39,-46,-50,-14,-8,34,42,46,2,-39]

theorem moments13 (j : ℕ) : DeepNewton.coeff (stencil 1 13) j =
    DeepNewton.coeff (descending 13 q13) j :=
  certify (g:=1) (b:=13) q13 (by decide +kernel) j

theorem deg9_13 : DeepNewton.coeff (stencil 1 13) 9 = 7377370 := by
  rw [moments13]
  decide +kernel

theorem deg10_13 : DeepNewton.coeff (stencil 1 13) 10 = 154113076 := by
  rw [moments13]
  decide +kernel

end A002956.Deep
