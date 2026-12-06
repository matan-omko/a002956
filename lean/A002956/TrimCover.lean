import A002956.TrimDescent

namespace A002956.Trim
open Finset Real Elementary Descent SieveRates
noncomputable section
variable {n : ℕ}

def Huge (n : ℕ) := 4900200 ≤ log (n:ℝ)
theorem Huge.large (h : Huge n) : Large n := by unfold Huge at h; unfold Large; linarith

private theorem box (m : ℕ) : a m ≤ (m+1)^m := by
  let encode (v : {v : Counts m // IsAtom v}) (i : Fin m) : Fin (m+1) :=
    ⟨v.val i,Nat.lt_succ_of_le (atom_entry_le v.property i)⟩
  have hi : Function.Injective encode := fun _ _ h =>
    Subtype.ext (funext fun i => congrArg Fin.val (congrFun h i))
  have h := Nat.card_le_card_of_injective encode hi
  simpa only [Nat.card_fun,Nat.card_eq_fintype_card (α:=Fin _),Fintype.card_fin,a] using h

private theorem factor (h : Large n) : 2*(4+(n:ℝ)^3) ≤ exp (√n/50) := by
  have hn : (10:ℝ) ≤ n := by
    have := power h (a:=1) (C:=10) (by norm_num) (by norm_num)
    rwa [rpow_one] at this
  have h4 : (n:ℝ)^4 ≤ exp (√n/50) := by
    rw [← log_le_iff_le_exp (by positivity),log_pow,sqrt_eq_rpow]
    have hh := (log_bound h).trans (rpow_le_rpow_of_exponent_le h.one
      (by norm_num : (1:ℝ)/200000 ≤ 1/2))
    push_cast
    linarith [log_nonneg h.one]
  exact le_trans (by nlinarith [one_le_pow₀ (n:=3) h.one,
    mul_le_mul_of_nonneg_right hn (by positivity : 0≤(n:ℝ)^3)]) h4

private theorem early (h : Huge n) {m : ℕ} (hl : ¬ Large m) :
    actual m ≤ exp (√n/50)*Z m := by
  have hz : 1 ≤ Z m := one_le_exp (mul_nonneg c_pos.le (sqrt_nonneg _))
  refine le_trans ?_ (le_mul_of_one_le_right (exp_pos _).le hz)
  by_cases hm : m < 16
  · have hbig : 10000^4 ≤ n := by
      have hh := power h.large (a:=1) (C:=10000^4) (by norm_num) (by norm_num)
      rw [rpow_one] at hh
      exact_mod_cast hh
    let M := max m 10000
    have hM : M = 10000 := max_eq_right (by omega)
    have hb : a m ≤ (M+1)^M :=
      (box m).trans ((Nat.pow_le_pow_left (Nat.add_le_add_right (le_max_left m 10000) 1) _).trans
        (Nat.pow_le_pow_right (by omega) (by omega)))
    have hM4 : M^4 ≤ n := by rwa [hM]
    exact (Nat.cast_le.mpr hb).trans (Certificate.absorption (le_max_right _ _) hM4)
  have hm' : (0:ℝ)<m := Nat.cast_pos.mpr (by omega)
  have ha : 0 < actual m := Nat.cast_pos.mpr (a_pos (by omega))
  have lg : 0 ≤ log (m:ℝ) := log_nonneg (by exact_mod_cast (show 1≤m by omega))
  have hp : exp 99 * √m ≤ √n := by
    rw [← exp_log (sqrt_pos.mpr hm'),← exp_add,← le_log_iff_exp_le (sqrt_pos.mpr h.large.pos),
      log_sqrt hm'.le,log_sqrt h.large.pos.le]
    unfold Large at hl
    unfold Huge at h
    linarith
  have he : (27/10:ℝ)^99 ≤ exp 99 := by
    have hu := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤27/10)
      (by linarith [exp_one_gt_d9] : (27/10:ℝ) ≤ exp 1) 99
    rw [←exp_nat_mul] at hu
    push_cast at hu
    rwa [mul_one] at hu
  have hc : logConstant ≤ 10000 := by
    have h2 : 2/log 2 ≤ 4 := (div_le_iff₀ (by linarith [log_two_gt_d9])).mpr
      (by linarith [log_two_gt_d9])
    unfold logConstant
    have hp : 0 ≤ 2/log 2 := by positivity
    linarith [pow_le_pow_left₀ hp h2 4]
  have hm9 : log (m:ℝ) ≤ 4900000 := by unfold Large at hl; linarith
  have hcoeff : logConstant * log (m:ℝ)^5 * 50 ≤ exp 99 := by
    apply le_trans _ he
    apply le_trans (b:=(10000:ℝ)*4900000^5*50) _ (by norm_num)
    gcongr
  rw [← log_le_iff_le_exp ha]
  apply (log_bounds (le_of_not_gt hm)).2.trans
  rw [le_div_iff₀ (by norm_num)]
  apply le_trans _ hp
  convert mul_le_mul_of_nonneg_right hcoeff (sqrt_nonneg m) using 1
  ring

/-- A sparse-support bound pays for all starting cases using only
200 additional units in the natural logarithm of the modulus. -/
theorem envelope (h : Huge n) (m : ℕ) (hm : m ≤ n) :
    actual m ≤ exp (√n/50)*Z m := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    by_cases hl : Large m
    case neg => exact early h hl
    have hm0 := hl.two
    obtain ⟨j,hj,eq⟩ := exists_mem_eq_sup (range (m/2+1)) (by simp) a
    have hj' : j ≤ m/2 := Nat.le_of_lt_succ (mem_range.mp hj)
    have hd : (m:ℝ)^Deep.exponent m * previous m ≤ exp (√n/50)*(Z m/(m:ℝ)^4) := by
      rw [previous,eq]
      apply (mul_le_mul_of_nonneg_left (ih j (by omega) (by omega))
        (by positivity : 0≤(m:ℝ)^Deep.exponent m)).trans
      rw [mul_left_comm]
      exact mul_le_mul_of_nonneg_left (shrink hl.two hj' (budget hl)) (exp_pos _).le
    have ht : (2:ℝ) ≤ (m:ℝ)^4 := by
      exact le_trans (by exact_mod_cast hl.two) (le_self_pow₀ hl.one (by decide))
    have hh := hd.trans (mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_left (zpos m).le (by norm_num : (0:ℝ)<2) ht) (exp_pos _).le)
    have hb : 2*(4+(m:ℝ)^3) ≤ exp (√n/50) := le_trans (by gcongr) (factor h.large)
    linarith only [hh,step hl,mul_le_mul_of_nonneg_right hb (zpos m).le]

theorem subgroup (h : Huge n) :
    (n:ℝ)^Deep.exponent n * previous n ≤ Z n/(n:ℝ)^4 := by
  obtain ⟨j,hj,eq⟩ := exists_mem_eq_sup (range (n/2+1)) (by simp) a
  have hj' : j ≤ n/2 := Nat.le_of_lt_succ (mem_range.mp hj)
  rw [previous,eq]
  apply (mul_le_mul_of_nonneg_left (envelope h j (by omega))
    (by positivity : 0≤(n:ℝ)^Deep.exponent n)).trans
  rw [mul_left_comm]
  exact (strong h.large j hj').le

theorem upper (h : Huge n) :
    actual n ≤ (5+(n:ℝ)^3)*Z n := by
  have hs := (subgroup h).trans (div_le_self (zpos _).le (one_le_pow₀ h.large.one))
  linarith only [step h.large,hs]

end
end A002956.Trim
