import A002956.KernelCount
import A002956.CoefficientAvoid
import A002956.ProfileRowKernel

namespace A002956.ProfileRow
open Finset LiftedParts Filter
noncomputable section

set_option maxHeartbeats 1600000 in
theorem six_algebra (f : ℕ → ℝ) {q : ℕ} (hq : 44≤q) :
    38*f q + (∑ r ∈ range (6+1), (([0,1,5,4,10,4,14] : List ℕ)[r]?.getD 0 : ℝ) *
      ((6:ℝ)*backward f r (q+1))) =
      Newton.applyShifts (shiftNumerators 6) f (q-44) := by
  norm_num [Newton.applyShifts,shiftNumerators,backward,sum_range_succ,Nat.choose]
  rw [show q-44+Int.toNat 39 = q+1-6 by omega,
    show q-44+Int.toNat 40 = q+1-5 by omega,
    show q-44+Int.toNat 41 = q+1-4 by omega,
    show q-44+Int.toNat 42 = q+1-3 by omega,
    show q-44+Int.toNat 43 = q+1-2 by omega,
    show q-44+Int.toNat 44 = q by omega,
    show q-44+Int.toNat 45 = q+1 by omega]
  ring

set_option maxHeartbeats 1600000 in
theorem seven_algebra (f : ℕ → ℝ) {q : ℕ} (hq : 44≤q) :
    97*f q + (∑ r ∈ range (7+1), (([0,1,6,6,18,12,24,30] : List ℕ)[r]?.getD 0 : ℝ) *
      ((7:ℝ)*backward f r (q+1))) =
      Newton.applyShifts (shiftNumerators 7) f (q-44) := by
  norm_num [Newton.applyShifts,shiftNumerators,backward,sum_range_succ,Nat.choose]
  rw [show q-44+Int.toNat 38 = q+1-7 by omega,
    show q-44+Int.toNat 39 = q+1-6 by omega,
    show q-44+Int.toNat 40 = q+1-5 by omega,
    show q-44+Int.toNat 41 = q+1-4 by omega,
    show q-44+Int.toNat 42 = q+1-3 by omega,
    show q-44+Int.toNat 43 = q+1-2 by omega,
    show q-44+Int.toNat 44 = q by omega,
    show q-44+Int.toNat 45 = q+1 by omega]
  ring


def OneTable (g : ℕ) (h : ℕ → ℕ) : Prop :=
  ∀ q : ℕ, 2<q → g≤q+1 → (count g 1 q:ℝ) =
    ∑ r ∈ range (g+1), (h r:ℝ)*((g:ℝ)*backward (partitionPart g) r (q+1))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem six {h : ℕ → ℕ} (freq : ∀ r, h r = ([0,1,5,4,10,4,14] : List ℕ)[r]?.getD 0)
    (one : OneTable 6 h) : Identity 6 := by
  have zero : Nat.card {v : Counts 6 // ZeroFree v} = 38 := KernelCount.certificate (by decide +kernel)
  filter_upwards [eventually_ge_atTop (44:ℕ)] with q hq
  rw [show maxDefect 6=1 by decide,sum_range_succ,sum_range_one,
      zero_count (by decide) (by omega),zero,Nat.cast_mul,one q (by omega) (by omega)]
  simp_rw [freq]
  norm_num only [Nat.cast_ofNat]
  exact six_algebra (partitionPart 6) hq

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem seven {h : ℕ → ℕ} (freq : ∀ r, h r = ([0,1,6,6,18,12,24,30] : List ℕ)[r]?.getD 0)
    (one : OneTable 7 h) : Identity 7 := by
  have zero : Nat.card {v : Counts 7 // ZeroFree v} = 97 := KernelCount.certificate (by decide +kernel)
  filter_upwards [eventually_ge_atTop (44:ℕ)] with q hq
  rw [show maxDefect 7=1 by decide,sum_range_succ,sum_range_one,
      zero_count (by decide) (by omega),zero,Nat.cast_mul,one q (by omega) (by omega)]
  simp_rw [freq]
  norm_num only [Nat.cast_ofNat]
  exact seven_algebra (partitionPart 7) hq

end
end A002956.ProfileRow
