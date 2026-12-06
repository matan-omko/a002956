import A002956.CoefficientFixed
import Mathlib.Data.Complex.ExponentialBounds

namespace A002956.Low
open Real LiftedParts Majorant
noncomputable section

/-- A scaled marking range, chosen to control the additive mass uniformly. -/
def marks (q : ℕ) := Nat.sqrt q / 10^20

def arg (b q : ℕ) := if b=0 then q else shiftedSize q b (marks q)

theorem arg_range {b q : ℕ} (hb : b ≤ 41600000) (hq : 10^210 ≤ q) :
    q ≤ arg b q ∧ (arg b q : ℝ) ≤ q + 2000*√q := by
  by_cases hz : b = 0
  · rw [arg,if_pos hz]; refine ⟨le_rfl,?_⟩
    exact le_add_of_nonneg_right (by positivity : (0:ℝ) ≤ 2000 * √q)
  rw [arg,if_neg hz,shiftedSize]
  refine ⟨by omega,?_⟩
  have hc : (b:ℝ)+((b:ℝ)+1)*((b:ℝ)+1) ≤ 10^16 := by
    have u : (b:ℝ) ≤ 41600000 := by exact_mod_cast hb
    have hh := mul_self_le_mul_self (by positivity : (0:ℝ)≤b+1) (add_le_add_right u 1)
    linarith only [u,hh]
  have hk : (((b/2:ℕ):ℝ)+1)*(b:ℝ) ≤ 10^20 := by
    exact_mod_cast (Nat.mul_le_mul (show b/2+1 ≤ 20800001 by omega) hb).trans
      (by norm_num : 20800001 * 41600000 ≤ 10^20)
  have hs : (Nat.sqrt q:ℝ) ≤ √q := le_sqrt_of_sq_le (by exact_mod_cast Nat.sqrt_le' q)
  have hr : (10:ℝ)^16 ≤ √q := le_sqrt_of_sq_le (by
    exact_mod_cast (show (10^16:ℕ)^2 ≤ q by omega))
  have hm : (marks q:ℝ)*10^20 ≤ Nat.sqrt q := by
    exact_mod_cast (Nat.div_mul_le_self (Nat.sqrt q) (10^20))
  have ha := mul_le_mul_of_nonneg_left hk (Nat.cast_nonneg (α:=ℝ) (marks q))
  push_cast
  linarith only [ha,hm,hc,hs,hr]

private theorem factor (q b : ℕ) :
    (q:ℝ)^((depth b:ℝ)/2) ≤ ((marks q:ℝ)+1)^depth b * exp (100*(b:ℝ)) := by
  have hm : (Nat.sqrt q:ℝ)+1 ≤ ((marks q:ℝ)+1)*10^20 := by
    exact_mod_cast (show Nat.sqrt q + 1 ≤ (marks q+1)*10^20 by unfold marks; omega)
  have he : (10:ℝ)^20 ≤ exp 100 := by
    refine (show (10:ℝ)^20 ≤ 2^100 by norm_num).trans ?_
    have hh := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤2)
      (show (2:ℝ) ≤ exp 1 by linarith [add_one_le_exp 1]) 100
    rwa [← exp_nat_mul,Nat.cast_ofNat,mul_one] at hh
  have hd : (depth b:ℝ) ≤ b := by
    exact_mod_cast (show depth b ≤ b by unfold depth; split <;> omega)
  refine (sqrt_factor q (depth b)).trans ((pow_le_pow_left₀ (by positivity) hm _).trans ?_)
  rw [mul_pow]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply (pow_le_pow_left₀ (by positivity) he (depth b)).trans
  rw [← exp_nat_mul,exp_le_exp]
  linarith

theorem marked {g b q : ℕ} (hb : b ≤ 41600000) (hq : 10^210 ≤ q) :
    (partBound g q b (marks q):ℝ) * (q:ℝ)^((depth b:ℝ)/2) ≤
      price g b * exp (100*(b:ℝ)) * partitionPart g (arg b q) := by
  have hh : partBound g q b (marks q) * (marks q+1)^depth b ≤
      Nat.card (KernelCode g)*partitions g b*partitions g (arg b q) := by
    by_cases hz : b=0
    · simp [hz,partBound,arg,depth]
    · simp only [partBound,arg,depth,if_neg hz,if_neg (show ¬(b=0 ∨ q≤b+2) by omega)]
      apply (Nat.le_div_iff_mul_le (by positivity)).mp
      exact min_le_right _ _
  apply (mul_le_mul_of_nonneg_left (factor q b)
    (Nat.cast_nonneg (α:=ℝ) (partBound g q b (marks q)))).trans
  rw [← mul_assoc,mul_right_comm (price g b)]
  apply mul_le_mul_of_nonneg_right _ (exp_pos _).le
  unfold price partitionPart
  exact_mod_cast hh
end
end A002956.Low
