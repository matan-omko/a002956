import A002956.PentagonalAux
import Mathlib.Analysis.SpecialFunctions.Log.Summable

namespace A002956.Circle
open Finset Filter Topology
noncomputable section
variable {q : ℂ}

theorem euler_multipliable (hq : ‖q‖ < 1) : Multipliable (fun n : ℕ => 1 - q^(n+1)) := by
  simp only [sub_eq_add_neg]
  apply Complex.multipliable_one_add_of_summable
  exact ((summable_nat_add_iff 1).mpr (summable_geometric_of_norm_lt_one hq)).neg

namespace Penta

theorem product_eq (hq : ‖q‖ < 1) :
    (∏' n : ℕ, (1 - q^(n+1))) = 1-q*F q 1 := by
  have hp := (euler_multipliable hq).tendsto_prod_tprod_nat
  have hs := ((series hq (by decide : 0 < 1)).mul_left q).tendsto_sum_nat
  have ht := (tendsto_const_nhds (x:=(1:ℂ))).sub hs
  have h (n : ℕ) : (∏ i ∈ range n, (1-q^(i+1))) =
      1-∑ i ∈ range n, q*term q 1 i := by
    have he (i : ℕ) : q*term q 1 i = block q 1 i - block q 1 (i+1) := by
      unfold term block
      rw [prod_range_succ,one_mul,pow_add,pow_one]
      ring
    simp_rw [he]
    rw [sum_range_sub',show block q 1 0 = 1 by simp [block],sub_sub_cancel]
    unfold block
    exact prod_congr rfl (fun i _ => by rw [Nat.add_comm i 1])
  simp_rw [← h] at ht
  exact tendsto_nhds_unique hp ht

/-- The smaller of the two pentagonal exponents at length k. -/
def degree (k : ℕ) : ℕ := ((k:ℤ)*(3*k-1)/2).toNat

theorem numerator_nonneg (k : ℕ) : 0 ≤ (k:ℤ)*(3*k-1) := by
  cases k with
  | zero => simp
  | succ k => exact mul_nonneg (by omega) (by omega)

theorem degree_succ (k : ℕ) : degree (k+1) = degree k + (3*k+1) := by
  have he : ((k:ℤ)+1)*(3*((k:ℤ)+1)-1) = (k:ℤ)*(3*k-1) + 2*(3*k+1) := by ring
  unfold degree
  rw [Nat.cast_add,Nat.cast_one,he]
  have := numerator_nonneg k
  omega

theorem degree_neg (k : ℕ) :
    ((-(k:ℤ)) * (3*(-(k:ℤ))-1)/2).toNat = degree k + k := by
  have he : (-(k:ℤ)) * (3*(-(k:ℤ))-1) = (k:ℤ)*(3*k-1) + 2*k := by ring
  rw [he,degree]
  have := numerator_nonneg k
  omega

theorem le_degree (k : ℕ) : k ≤ degree k := by
  induction k with
  | zero => exact Nat.zero_le _
  | succ k ih => rw [degree_succ]; omega

def small (q : ℂ) (k : ℕ) := (-1:ℂ)^k * q^(degree k)
def large (q : ℂ) (k : ℕ) := small q k * q^k
def remainder (q : ℂ) (k : ℕ) := small q k * F q k

theorem small_bound (hq : ‖q‖ < 1) (k : ℕ) : ‖small q k‖ ≤ ‖q‖^k := by
  simp only [small,norm_mul,norm_pow,norm_neg,norm_one,one_pow,one_mul]
  exact pow_le_pow_of_le_one (norm_nonneg _) hq.le (le_degree k)

theorem small_sum (hq : ‖q‖ < 1) : Summable (small q) :=
  (summable_geometric_of_lt_one (norm_nonneg q) hq).of_norm_bounded _ (small_bound hq)

theorem large_sum (hq : ‖q‖ < 1) : Summable (large q) := by
  apply (small_sum hq).norm.of_norm_bounded
  intro k
  rw [large,norm_mul,norm_pow]
  exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hq.le)

theorem pair (hq : ‖q‖ < 1) {k : ℕ} (hk : 0 < k) :
    small q k + large q k = remainder q k - remainder q (k+1) := by
  unfold remainder large small
  rw [F_rec hq hk,degree_succ,pow_add q (degree k),pow_succ (-1:ℂ)]
  ring

theorem tendsto_remainder (hq : ‖q‖ < 1) :
    Tendsto (fun n : ℕ => remainder q (n+1)) atTop (𝓝 0) := by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  have hs := ((summable_nat_add_iff 1).mpr (small_sum hq)).norm.tendsto_atTop_zero
  apply squeeze_zero (fun n => norm_nonneg _)
    (fun n => (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left
      (F_bound hq (Nat.succ_pos n)) (norm_nonneg (small q (n+1)))))
  simpa only [zero_mul] using hs.mul_const (∑' j, major q j)

end Penta
end
end A002956.Circle
