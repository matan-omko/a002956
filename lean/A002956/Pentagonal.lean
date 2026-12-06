import A002956.PentagonalBase

namespace A002956.Circle
open Finset Filter Topology
noncomputable section
variable {q : ℂ}

namespace Penta

theorem paired_sum (hq : ‖q‖ < 1) :
    HasSum (fun k : ℕ => small q (k+1) + large q (k+1)) (remainder q 1) := by
  have hs := (summable_nat_add_iff 1).mpr ((small_sum hq).add (large_sum hq))
  apply hs.hasSum_iff_tendsto_nat.mpr
  have he (n : ℕ) : (∑ k ∈ range n, (small q (k+1) + large q (k+1))) =
      remainder q 1 - remainder q (n+1) := by
    simp_rw [show ∀ k : ℕ, small q (k+1) + large q (k+1) =
        remainder q (k+1) - remainder q (k+1+1) from fun k => pair hq (Nat.succ_pos k)]
    exact sum_range_sub' (fun i => remainder q (i+1)) n
  simp_rw [he]
  simpa only [sub_zero] using (tendsto_const_nhds (x:=remainder q 1)).sub (tendsto_remainder hq)

def thetaTerm (q : ℂ) (k : ℤ) := (-1:ℂ)^k * q^((k*(3*k-1)/2).toNat)

theorem theta_nat (q : ℂ) (k : ℕ) : thetaTerm q k = small q k := by
  rw [thetaTerm,zpow_natCast]
  rfl

theorem theta_neg (q : ℂ) (k : ℕ) : thetaTerm q (-(k:ℤ)) = large q k := by
  rw [thetaTerm,degree_neg,zpow_neg,zpow_natCast,← inv_pow,inv_neg_one,pow_add,
    large,small,mul_assoc]

theorem total (hq : ‖q‖ < 1) :
    (∑' n : ℕ, small q n) + (∑' n : ℕ, large q (n+1)) =
      ∏' n : ℕ, (1-q^(n+1)) := by
  have hs := (summable_nat_add_iff 1).mpr (small_sum hq)
  have hl := (summable_nat_add_iff 1).mpr (large_sum hq)
  rw [(small_sum hq).tsum_eq_zero_add,add_assoc,← (paired_sum hq).unique (hs.hasSum.add hl.hasSum),
    product_eq hq]
  simp [remainder,small,degree,sub_eq_add_neg]

end Penta

open Penta

/-- Euler's pentagonal identity with absolute convergence on the open unit disk. -/
theorem pentagonal_hasSum (hq : ‖q‖ < 1) :
    HasSum (fun k : ℤ => (-1 : ℂ)^k * q^((k*(3*k-1)/2).toNat))
      (∏' n : ℕ, (1 - q^(n+1))) := by
  change HasSum (thetaTerm q) _
  rw [← total hq]
  apply HasSum.of_nat_of_neg_add_one
  · simp_rw [theta_nat]
    exact (small_sum hq).hasSum
  · simp_rw [← Nat.cast_add_one,theta_neg]
    exact ((summable_nat_add_iff 1).mpr (large_sum hq)).hasSum

theorem pentagonal (hq : ‖q‖ < 1) :
    (∏' n : ℕ, (1 - q^(n+1))) =
      ∑' k : ℤ, (-1 : ℂ)^k * q^((k*(3*k-1)/2).toNat) :=
  (pentagonal_hasSum hq).tsum_eq.symm

end
end A002956.Circle
