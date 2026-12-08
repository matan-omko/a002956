import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic

namespace A002956.Circle.Penta
open Finset Filter Topology
noncomputable section

variable {q : ℂ}

/-- Product of n successive Euler factors, starting at k. -/
def block (q : ℂ) (k n : ℕ) := ∏ j ∈ range n, (1-q^(k+j))

def term (q : ℂ) (k n : ℕ) := q^(k*n) * block q k n

def F (q : ℂ) (k : ℕ) := ∑' n, term q k n

def major (q : ℂ) (n : ℕ) : ℝ := ‖q‖^n * Real.exp (∑' j : ℕ, ‖q‖^j)

theorem major_summable (hq : ‖q‖ < 1) : Summable (major q) :=
  (summable_geometric_of_lt_one (norm_nonneg q) hq).mul_right _

theorem term_le (hq : ‖q‖ < 1) {k : ℕ} (hk : 0 < k) (n : ℕ) :
    ‖term q k n‖ ≤ major q n := by
  rw [term,norm_mul,norm_pow,major]
  apply mul_le_mul _ _ (norm_nonneg _) (by positivity)
  · exact pow_le_pow_of_le_one (norm_nonneg _) hq.le (Nat.le_mul_of_pos_left n hk)
  · calc
      _ ≤ ∏ j ∈ range n, Real.exp (‖q‖^j) := by
        apply (Finset.norm_prod_le _ _).trans
        apply Finset.prod_le_prod (fun _ _ => norm_nonneg _)
        intro j _
        apply (norm_sub_le _ _).trans
        rw [norm_one,norm_pow,add_comm]
        exact (add_le_add_right (pow_le_pow_of_le_one (norm_nonneg q) hq.le
          (Nat.le_add_left j k)) _).trans (Real.add_one_le_exp _)
      _ ≤ _ := by
        rw [← Real.exp_sum]
        exact Real.exp_le_exp.mpr ((summable_geometric_of_lt_one (norm_nonneg q) hq).sum_le_tsum
          _ (fun _ _ => by positivity))

theorem series (hq : ‖q‖ < 1) {k : ℕ} (hk : 0 < k) : HasSum (term q k) (F q k) :=
  ((major_summable hq).of_norm_bounded _ (term_le hq hk)).hasSum

theorem F_bound (hq : ‖q‖ < 1) {k : ℕ} (hk : 0 < k) :
    ‖F q k‖ ≤ ∑' n : ℕ, major q n :=
  (norm_tsum_le_tsum_norm (series hq hk).summable.norm).trans
    ((series hq hk).summable.norm.tsum_le_tsum (term_le hq hk) (major_summable hq))

def aux (q : ℂ) (k n : ℕ) := q^((k+1)*n) * block q k n

theorem aux_series (hq : ‖q‖ < 1) (k : ℕ) :
    HasSum (aux q k) (1+q^(k+1)*(1-q^k)*F q (k+1)) := by
  rw [← hasSum_nat_add_iff' 1,sum_range_one,show aux q k 0 = 1 by simp [aux,block],
    add_sub_cancel_left]
  have he (n : ℕ) : aux q k (n+1) = q^(k+1)*(1-q^k)*term q (k+1) n := by
    unfold aux term block
    rw [prod_range_succ',Nat.mul_succ,pow_add]
    have hp : (∏ j ∈ range n, (1-q^(k+(j+1)))) =
        ∏ j ∈ range n, (1-q^(k+1+j)) := by
      apply prod_congr rfl; intro j _; rw [show k+(j+1) = k+1+j by omega]
    rw [hp,Nat.add_zero]
    ring
  simp_rw [he]
  exact (series hq (Nat.succ_pos k)).mul_left _

/-- The two adjacent shifted sums cancel, leaving a first-order recurrence. -/
theorem F_rec (hq : ‖q‖ < 1) {k : ℕ} (hk : 0 < k) :
    F q k = 1+q^k-q^(3*k+1)*F q (k+1) := by
  have hs := (hasSum_nat_add_iff' 1).mpr (series hq hk)
  rw [sum_range_one,show term q k 0 = 1 by simp [term,block]] at hs
  have he (n : ℕ) : term q k (n+1) = q^k*term q k n - q^(2*k)*aux q k n := by
    unfold term aux block
    rw [prod_range_succ,Nat.mul_succ,pow_add,pow_add q k n,Nat.succ_mul k n,pow_add q (k*n) n,
      two_mul,pow_add q k k]
    ring
  simp_rw [he] at hs
  have h := hs.unique (((series hq hk).mul_left (q^k)).sub ((aux_series hq k).mul_left (q^(2*k))))
  have hn : 1-q^k ≠ 0 := sub_ne_zero.mpr (fun h => by
    have hl : ‖q^k‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hq hk.ne'
    rw [← h,norm_one] at hl
    exact lt_irrefl _ hl)
  apply mul_left_cancel₀ hn
  rw [show 3*k+1 = k+k+(k+1) by omega, pow_add q (k+k),pow_add q k k]
  rw [two_mul,pow_add q k k] at h
  linear_combination h

end
end A002956.Circle.Penta
