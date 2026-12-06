import A002956.Moments
import A002956.Stencils

namespace A002956
namespace Newton

/-- Coefficients of the exact quotient after division by (Y−1)^(J+1).
The common denominator g has been cleared. Every identity is verified below
as an identity of operators on an arbitrary sequence. -/
def remainders : ℕ → List (ℤ × ℤ)
  | 1 => [(-27, 5), (-26, 25), (-25, 69), (-24, 139), (-23, 226), (-22, 311), (-21, 373), (-20, 383), (-19, 309), (-18, 135), (-17, -131), (-16, -449), (-15, -765), (-14, -1009), (-13, -1108), (-12, -1011), (-11, -712), (-10, -254), (-9, 273), (-8, 758), (-7, 1105), (-6, 1239), (-5, 1148), (-4, 879), (-3, 532), (-2, 207), (-1, -54), (0, 212), (1, 75), (2, 15)]
  | 2 => [(-29, 22), (-28, 60), (-27, 68), (-26, 8), (-25, -116), (-24, -270), (-23, -362), (-22, -236), (-21, 124), (-20, 582), (-19, 904), (-18, 870), (-17, 350), (-16, -515), (-15, -1314), (-14, -1604), (-13, -1150), (-12, -107), (-11, 1102), (-10, 1755), (-9, 1518), (-8, 588), (-7, -486), (-6, -1111), (-5, -1078), (-4, -498), (-3, 76), (-2, 304), (-1, 326), (0, 228), (1, 72)]
  | 3 => [(-44, -198), (-43, -312), (-42, 192), (-41, 1074), (-40, 1590), (-39, 966), (-38, -1344), (-37, -4998), (-36, -6828), (-35, -3504), (-34, 4959), (-33, 14208), (-32, 17817), (-31, 10224), (-30, -8571), (-29, -27768), (-28, -34047), (-27, -21105), (-26, 6651), (-25, 36006), (-24, 49086), (-23, 35943), (-22, 3219), (-21, -32718), (-20, -53757), (-19, -47844), (-18, -16728), (-17, 21942), (-16, 47718), (-15, 46677), (-14, 21597), (-13, -11274), (-12, -33865), (-11, -33094), (-10, -15211), (-9, 5998), (-8, 17548), (-7, 15907), (-6, 6244), (-5, -3491), (-4, -5960), (-3, -3766), (-2, -1492), (-1, 554), (0, 1206), (1, 540)]
  | 4 => [(-23, -160), (-22, 96), (-21, 592), (-20, 424), (-19, -1168), (-18, -2520), (-17, 288), (-16, 4504), (-15, 4252), (-14, -2956), (-13, -8624), (-12, -3280), (-11, 6420), (-10, 9116), (-9, 432), (-8, -7624), (-7, -5692), (-6, 2306), (-5, 5270), (-4, 846), (-3, -2166), (-2, -904), (-1, 160), (0, 400)]
  | 5 => [(-29, 600), (-28, -1000), (-27, -2560), (-26, 1280), (-25, 9680), (-24, 6280), (-23, -21440), (-22, -29680), (-21, 14020), (-20, 66800), (-19, 33560), (-18, -75000), (-17, -101065), (-16, 10550), (-15, 129755), (-14, 82625), (-13, -72280), (-12, -121655), (-11, -26480), (-10, 86410), (-9, 71750), (-8, -16455), (-7, -60245), (-6, -17895), (-5, 26735), (-4, 16150), (-3, -5585), (-2, -5555), (-1, -925), (0, 1625)]
  | 6 => [(-5, 84), (-4, -360), (-3, 636), (-2, -552), (-1, 222)]
  | 7 => [(-6, -210), (-5, 1218), (-4, -2856), (-3, 3486), (-2, -2268), (-1, 672)]
  | 8 => []
  | 9 => []
  | _ => []

/-- All nine numerator and remainder supports begin at or above −44. -/
def applyShifts (t : List (ℤ × ℤ)) (f : ℕ → ℝ) (k : ℕ) : ℝ :=
  (t.map fun (s,c) => (c:ℝ)*f (k + (44+s).toNat)).sum

noncomputable def mainTerm (g : ℕ) (f : ℕ → ℝ) (k : ℕ) : ℝ :=
  (g:ℝ) * ∑ j ∈ Finset.range (degree g+1),
    (((moments g)[j]?.getD 0 : ℚ) : ℝ) * delta f j (k+44)

def shifted (v : List (ℤ×ℤ)) (j : ℕ) : List Term :=
  v.map fun (s,c) => ((c:ℚ),j,(44+s).toNat)

def mainTerms (g : ℕ) : List Term :=
  (List.range (degree g+1)).map fun j =>
    ((g:ℚ) * (moments g)[j]?.getD 0,j,44)

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem certificate (g : ℕ) (h1 : 1≤g) (h9 : g≤9) :
    compile (shifted (shiftNumerators g) 0) =
      plus (compile (mainTerms g)) (compile (shifted (remainders g) (degree g+1))) := by
  interval_cases g <;> decide +kernel

private theorem apply_shifted (v : List (ℤ×ℤ)) (f : ℕ→ℝ) (k j : ℕ) :
    eval f k (compile (shifted v j)) = applyShifts v (delta f j) k := by
  rw [eval_compile]
  simp [shifted,applyShifts,List.map_map,Function.comp_def]

private theorem apply_main (g : ℕ) (f : ℕ→ℝ) (k : ℕ) :
    eval f k (compile (mainTerms g)) = mainTerm g f k := by
  rw [eval_compile]
  simp only [mainTerms, mainTerm, List.map_map, Function.comp_def, Rat.cast_mul, Rat.cast_natCast,
    Finset.mul_sum, mul_assoc]
  rw [← List.sum_toFinset _ List.nodup_range]
  congr 1
  ext j
  simp

theorem exact_row (g : ℕ) (h1 : 1≤g) (h9 : g≤9) (f : ℕ → ℝ) (k : ℕ) :
    applyShifts (shiftNumerators g) f k =
      mainTerm g f k + applyShifts (remainders g) (delta f (degree g+1)) k := by
  have he := congrArg (eval f k) (certificate g h1 h9)
  simpa only [eval_plus,apply_main,apply_shifted,delta] using he

end Newton
end A002956
