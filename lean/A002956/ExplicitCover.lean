import A002956.ExplicitDescent

namespace A002956.Explicit
open Finset Real Elementary Descent SieveRates
noncomputable section
variable {n : ℕ}

def Huge (n : ℕ) := 4000000000000 ≤ log (n:ℝ)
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
      (by norm_num : (1:ℝ)/1000000 ≤ 1/2))
    push_cast
    linarith [log_nonneg h.one]
  exact le_trans (by nlinarith [one_le_pow₀ (n:=3) h.one,
    mul_le_mul_of_nonneg_right hn (by positivity : 0≤(n:ℝ)^3)]) h4

/-- The small orders are paid for directly by the final input's exponential slack. -/
theorem envelope (h : Huge n) (m : ℕ) (hm : m ≤ n) :
    actual m ≤ exp (√n/50)*Z m := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    by_cases hs : m^4 ≤ n
    · let M := max m 10000
      have hbig : 10000^4 ≤ n := by
        have hh := power h.large (a:=1) (C:=10000^4) (by norm_num) (by norm_num)
        rw [rpow_one] at hh
        exact_mod_cast hh
      have hM : M^4 ≤ n := by
        unfold M
        rcases le_total m 10000 with ht|ht
        · rwa [max_eq_right ht]
        · rwa [max_eq_left ht]
      have hb : a m ≤ (M+1)^M :=
        (box m).trans ((Nat.pow_le_pow_left (Nat.add_le_add_right (le_max_left m 10000) 1) _).trans
          (Nat.pow_le_pow_right (by omega) (le_max_left _ _)))
      have he := Certificate.absorption (le_max_right _ _) hM
      have hz : 1 ≤ Z m := one_le_exp (mul_nonneg c_pos.le (sqrt_nonneg _))
      exact (le_trans (Nat.cast_le.mpr hb) he).trans (le_mul_of_one_le_right (exp_pos _).le hz)
    have hm' : 0<m := Nat.pos_of_ne_zero (by intro he; simp [he] at hs)
    have hl : Large m := by
      have he := log_le_log h.large.pos (Nat.cast_le.mpr (le_of_not_ge hs))
      rw [Nat.cast_pow,log_pow] at he
      unfold Large
      unfold Huge at h
      push_cast at he
      linarith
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

theorem local_bound (h : Huge n) :
    |actual n - Deep.localSum 9 n| ≤ Certificate.radiusAt 1 9 n := by
  rw [Certificate.radiusAt,Nat.cast_one,one_mul]
  exact (Certificate.finite_step (ready h.large (by decide))).trans (add_le_add le_rfl (subgroup h))

end
end A002956.Explicit
