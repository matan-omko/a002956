import A002956.QuantRowsWeight
import A002956.DeepProfileOrder

namespace A002956.Explicit
open Real Elementary Balance Descent DeepProfile LiftedParts
noncomputable section
variable {g b q : ℕ}

/-- A single bound for the number of records of the kernel and negative parts. -/
theorem ledger_bound (hi : g≤9) (hb : b≤7) :
    (Nat.card (Balance.Ledger g b):ℝ) ≤ exp 2000 := by
  have hv : Nat.card (Balance.Ledger g b) ≤ 18^72 := by
    simp only [Balance.Ledger, Nat.card_fun, Nat.card_prod]
    simp only [Nat.card_eq_fintype_card, Fintype.card_fin]
    have hp : (b+1)*g ≤ 72 := by nlinarith
    exact (Nat.pow_le_pow_left (by omega : g+b+1≤18) _).trans
      (Nat.pow_le_pow_right (by decide) hp)
  have ha : (18:ℝ)≤exp 18 := by linarith [add_one_le_exp 18]
  have hp := pow_le_pow_left₀ (by norm_num) ha 72
  rw [←exp_nat_mul] at hp
  exact (show (Nat.card (Balance.Ledger g b):ℝ)≤18^72 by exact_mod_cast hv).trans
    (hp.trans (exp_le_exp.mpr (by norm_num)))

/-- Mark ten blocks. The elementary coefficient majorant suffices here. -/
theorem balance_explicit (hg : 0<g) (hi : g≤9) (hb : b≤7) (hq : 10^50 ≤ q) :
    |Balance.error g b q| ≤ exp (10^27)*Z (g*q)/(q:ℝ)^(13/4:ℝ) := by
  have h1 : (1:ℝ)≤q := by exact_mod_cast (show 1≤q by omega)
  have qp : (0:ℝ)<q := by linarith
  have hw : ((q+b+Nat.sqrt q*spanCost g b 10:ℕ):ℝ) ≤ q + 2000 * √q := by
    have hs : (Nat.sqrt q:ℝ)≤√q := Real.le_sqrt_of_sq_le (by exact_mod_cast Nat.sqrt_le' q)
    have hcost : (spanCost g b 10:ℝ)≤1620 := by
      exact_mod_cast (show spanCost g b 10 ≤ 1620 by unfold spanCost; nlinarith)
    have hb' : (b:ℝ)≤7 := by exact_mod_cast hb
    push_cast
    nlinarith [Real.one_le_sqrt.mpr h1,mul_le_mul hs hcost (by positivity) (by positivity)]
  have hw' := DeepBalance.window_bound hg (by norm_num : (0:ℝ)≤2000) hw
  have hm := balance_bound (q:=q) (r:=10) (b:=b) hg (by omega) (Nat.sqrt q)
  have hf := (mul_le_mul_of_nonneg_left (sqrt_factor q 10)
    (abs_nonneg (Balance.error g b q))).trans hm
  rw [le_div_iff₀ (by positivity)]
  have hq' := rpow_le_rpow_of_exponent_le h1 (by norm_num : (13/4:ℝ)≤(↑(10:ℕ):ℝ)/2)
  apply ((mul_le_mul_of_nonneg_left hq' (abs_nonneg (Balance.error g b q))).trans hf).trans
  have hz := zpos (g*q)
  apply (mul_le_mul (ledger_bound hi hb) hw' (Nat.cast_nonneg _) (exp_pos _).le).trans
  rw [←mul_assoc,←exp_add]
  apply mul_le_mul_of_nonneg_right _ hz.le
  have hsg : √(g:ℝ)≤3 := sqrt_le_iff.mpr ⟨by norm_num,by norm_num; exact_mod_cast hi⟩
  apply exp_le_exp.mpr
  nlinarith only [mul_le_mul constants.2 hsg (sqrt_nonneg _) (by norm_num)]

private theorem long_gap (hq : 10^50 ≤ q) :
    (q:ℝ)*exp (-(c/6*√(q:ℝ))) ≤ 1/(q:ℝ)^(13/4:ℝ) := by
  have h1 : (1:ℝ)≤q := by exact_mod_cast (show 1≤q by omega)
  have qp : (0:ℝ)<q := by linarith
  have hl : 200 ≤ √(√(q:ℝ)) := by
    have hh : (10:ℝ)^50 ≤ q := by exact_mod_cast hq
    apply le_sqrt_of_sq_le
    apply le_sqrt_of_sq_le
    linarith only [hh]
  have ht := log_le_sub_one_of_pos (by positivity : 0<√(√(q:ℝ)))
  rw [log_sqrt (by positivity),log_sqrt qp.le] at ht
  have hu : ((5:ℕ):ℝ)*log q ≤ c/6*√(q:ℝ) := by
    push_cast
    nlinarith only [ht, mul_le_mul_of_nonneg_right hl (sqrt_nonneg (√(q:ℝ))),
      sq_sqrt (sqrt_nonneg (q:ℝ)),mul_le_mul_of_nonneg_right constants.1 (sqrt_nonneg (q:ℝ))]
  have he := exp_le_exp.mpr hu
  rw [exp_nat_mul,exp_log qp,show (5:ℕ)=4+1 by decide,pow_succ] at he
  apply le_trans (b:=1/(q:ℝ)^4)
  · rw [exp_neg,←div_eq_mul_inv,div_le_div_iff₀ (exp_pos _) (by positivity),one_mul,mul_comm]
    exact he
  · apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
    rw [←rpow_natCast]
    exact rpow_le_rpow_of_exponent_le h1 (by norm_num)

theorem endpoint_explicit (hg : 0<g) (hi : g≤9) (hb : b≤7) (hq : 10^50 ≤ q) :
    |(freeCount g b q:ℝ) - ProfileRow.count g b q| ≤
      exp (10^27)*Z (g*q)/(q:ℝ)^(13/4:ℝ) := by
  have ht : tailConstant g b ≤ exp (10^27) := by
    have hg' : (g:ℝ) ≤ 9 := by exact_mod_cast hi
    have hb' : (b:ℝ) ≤ 7 := by exact_mod_cast hb
    have hr : 2*(g:ℝ) ≤ exp 18 := by linarith [add_one_le_exp 18]
    have hc : SieveRates.excess g b ≤ exp 126 := by
      unfold SieveRates.excess
      apply exp_le_exp.mpr
      exact (mul_le_mul hb' (mul_le_mul (div_le_div_of_nonneg_right constants.2
        (by norm_num : (0:ℝ)≤2)) hg' (by positivity) (by norm_num))
        (by have := c_pos; positivity) (by norm_num)).trans (by norm_num)
    unfold tailConstant
    apply (mul_le_mul (mul_le_mul hr (ledger_bound hi hb) (by positivity)
      (exp_pos _).le) hc (by unfold SieveRates.excess; positivity) (by positivity)).trans
    rw [←exp_add,←exp_add,exp_le_exp]; norm_num
  have hz := zpos (g*q)
  apply (DeepProfile.exponential (b:=b) (q:=q) hg (by omega) (by omega)).trans
  rw [mul_assoc (tailConstant g b * Z (g*q))]
  exact (mul_le_mul (mul_le_mul_of_nonneg_right ht hz.le) (long_gap hq)
    (by positivity) (by positivity)).trans_eq (by ring)
end
end A002956.Explicit
