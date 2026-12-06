import A002956.WindowCertificate
import A002956.CoreExplicit
import Mathlib.Data.Complex.ExponentialBounds

namespace A002956.Trim
open Real Elementary Descent SieveRates
noncomputable section
variable {n : ℕ}

def Large (n : ℕ) := 4900000 ≤ log (n:ℝ)

theorem Large.two (h : Large n) : 2 ≤ n := by
  unfold Large at h
  exact_mod_cast (show (1:ℝ) < n from (log_pos_iff (Nat.cast_nonneg n)).mp (by linarith))

theorem Large.pos (h : Large n) : 0 < (n:ℝ) :=
  Nat.cast_pos.mpr (by have := h.two; omega)

theorem Large.one (h : Large n) : 1 ≤ (n:ℝ) :=
  by exact_mod_cast (show 1 ≤ n by have := h.two; omega)

theorem constants : 1 ≤ c ∧ c ≤ 4 := by
  have hl : 4 ≤ √(24:ℝ) := by
    nlinarith [sq_sqrt (show (0:ℝ) ≤ 24 by norm_num), sqrt_nonneg (24:ℝ)]
  have hu : √(24:ℝ) ≤ 5 := by nlinarith [sq_sqrt (show (0:ℝ) ≤ 24 by norm_num)]
  unfold c
  constructor
  · nlinarith [one_le_pi_div_two]
  · nlinarith [pi_le_four,pi_pos]

private theorem exp_lower (k : ℕ) : ((27:ℝ)/10)^k ≤ exp k := by
  have h : (27:ℝ)/10 ≤ exp 1 := by linarith [Real.exp_one_gt_d9]
  simpa only [←exp_nat_mul,mul_one] using pow_le_pow_left₀ (by norm_num) h k

theorem log_bound (h : Large n) :
    256 * log (n:ℝ) ≤ (n:ℝ)^(1/200000:ℝ) := by
  rw [rpow_def_of_pos h.pos]
  let y := log (n:ℝ) * (1/200000)
  have hy : 45/2 ≤ y := by unfold Large at h; unfold y; linarith
  have ht : (2:ℝ)*10^9 ≤ exp 22 := by
    have := exp_lower 22
    norm_num at this
    linarith
  have hs : y/16 ≤ exp (y-22) := by linarith [add_one_le_exp (y-22)]
  have hx := mul_le_mul ht hs (by linarith) (exp_pos _).le
  rw [← exp_add,add_sub_cancel] at hx
  unfold y at *
  linarith

theorem power (h : Large n) {a C : ℝ} (ha : 1/101000 ≤ a) (hc : C ≤ 10^20) :
    C ≤ (n:ℝ)^a := by
  rw [rpow_def_of_pos h.pos]
  have h50 : (10:ℝ)^20 ≤ exp 48 := by
    have := exp_lower 48
    norm_num at this
    linarith
  refine hc.trans (h50.trans (exp_le_exp.mpr ?_))
  unfold Large at h
  linarith [mul_le_mul h ha (by norm_num) (by linarith)]

theorem gap (h : Large n) {a b C : ℝ} (hab : 1/101000 ≤ b-a) (hc : C ≤ 10^20) :
    C*(n:ℝ)^a ≤ (n:ℝ)^b := by
  have hh := power h hab hc
  rw [rpow_sub h.pos] at hh
  exact (le_div_iff₀ (rpow_pos_of_pos h.pos _)).mp hh

theorem power_small (h : Large n) {a C : ℝ} (ha : 1/800000 ≤ a) (hc : C ≤ 420) :
    C ≤ (n:ℝ)^a := by
  rw [rpow_def_of_pos h.pos]
  have h10 : (420:ℝ) ≤ exp (6+1/8) := by
    rw [exp_add]
    refine le_trans ?_ (mul_le_mul (show (27/10:ℝ)^6 ≤ exp 6 by simpa using exp_lower 6) (add_one_le_exp (1/8)) (by norm_num) (exp_pos _).le)
    norm_num
  refine hc.trans (h10.trans (exp_le_exp.mpr ?_))
  unfold Large at h
  linarith [mul_le_mul h ha (by norm_num) (by linarith)]

theorem gap_small (h : Large n) {a b C : ℝ} (hab : 1/800000 ≤ b-a) (hc : C ≤ 420) :
    C*(n:ℝ)^a ≤ (n:ℝ)^b := by
  have hh := power_small h hab hc
  rw [rpow_sub h.pos] at hh
  exact (le_div_iff₀ (rpow_pos_of_pos h.pos _)).mp hh

theorem round_bound (h : Large n) :
    (rounds n:ℝ) ≤ 4*log (n:ℝ) := by
  have hl := log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2⁻¹)
  rw [log_inv] at hl
  exact (rounds_le h.two).trans
    (mul_le_mul_of_nonneg_right ((div_le_iff₀ (by linarith : 0 < log 2)).mpr (by linarith))
      (log_nonneg h.one))

theorem four (h : Large n) {a b : ℝ} (hab : 4/200000 ≤ b-a) :
    1000000 * log (n:ℝ)^4 * (n:ℝ)^a ≤ (n:ℝ)^b := by
  have hl := pow_le_pow_left₀ (mul_nonneg (by norm_num) (log_nonneg h.one)) (log_bound h) 4
  rw [mul_pow,← rpow_mul_natCast h.pos.le] at hl
  have ha : (1/200000:ℝ)*(↑(4:ℕ)) ≤ b-a := by push_cast; linarith
  have hb := hl.trans (rpow_le_rpow_of_exponent_le h.one ha)
  rw [rpow_sub h.pos] at hb
  exact (le_div_iff₀ (rpow_pos_of_pos h.pos _)).mp
    ((mul_le_mul_of_nonneg_right (by norm_num) (by positivity)).trans hb)

private theorem sharp_round (h : Large n) :
    (rounds n:ℝ) ≤ 1.443 * log (n:ℝ) := by
  have hn := h.two
  have hpow : (2:ℝ)^Nat.log 2 n ≤ n := by
    exact_mod_cast Nat.pow_log_le_self 2 (by omega : n≠0)
  have hh := Real.log_le_log (by positivity) hpow
  rw [Real.log_pow] at hh
  rw [rounds,Nat.cast_add,Nat.cast_one]
  unfold Large at h
  linarith [mul_le_mul_of_nonneg_left log_two_gt_d9.le (Nat.cast_nonneg (Nat.log 2 n))]

private theorem sharp_log (h : Large n) :
    2.5 * log (n:ℝ) ≤ (n:ℝ)^(1/300000:ℝ) := by
  have h0 : (2.5:ℝ)*4900000 ≤ exp (4900000/300000) := by
    have he := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤2.7182818283) exp_one_gt_d9.le 16
    rw [← exp_nat_mul] at he
    have hh := sum_le_exp_of_nonneg (by norm_num : (0:ℝ)≤(1/3)) 6
    rw [show (4900000:ℝ)/300000 = ↑(16:ℕ)*1 + (1/3) by norm_num,exp_add]
    refine le_trans ?_ (mul_le_mul he hh (by positivity) (exp_pos _).le)
    norm_num [Finset.sum_range_succ,Nat.factorial]
  rw [rpow_def_of_pos h.pos]
  have hx := h
  unfold Large at hx
  let z := log (n:ℝ)*(1/300000)-4900000/300000
  have ha : log (n:ℝ)/4900000 ≤ exp z := by
    have he := add_one_le_exp z
    unfold z at *
    linarith
  have hb := mul_le_mul h0 ha (by linarith) (exp_pos _).le
  rw [←exp_add,show 4900000/300000+z=log (n:ℝ)*(1/300000) by unfold z; ring] at hb
  linarith

theorem floor_cube (h : Large n) {a b : ℝ} (hab : 3/300000 ≤ b-a)
    {k : ℕ} (hk : k ≤ 5) :
    k*(rounds n)^3*Sparse.cutoff a n ≤ Sparse.cutoff b n := by
  apply Nat.le_floor
  push_cast
  have hh : (k:ℝ) ≤ 5 := by exact_mod_cast hk
  have hm : (Sparse.cutoff a n:ℝ) ≤ (n:ℝ)^a := Nat.floor_le (by positivity)
  have hu := pow_le_pow_left₀ (mul_nonneg (by norm_num) (log_nonneg h.one)) (sharp_log h) 3
  rw [←rpow_mul_natCast h.pos.le] at hu
  have ha : (1/300000:ℝ)*(↑(3:ℕ)) ≤ b-a := by push_cast; linarith
  have hb := hu.trans (rpow_le_rpow_of_exponent_le h.one ha)
  rw [rpow_sub h.pos] at hb
  calc
    _ ≤ 5*(1.443*log (n:ℝ))^3*(n:ℝ)^a := by gcongr; exact sharp_round h
    _ ≤ (2.5*log (n:ℝ))^3*(n:ℝ)^a := by
      rw [mul_pow,mul_pow,←mul_assoc]
      gcongr
      norm_num
    _ ≤ _ := (le_div_iff₀ (rpow_pos_of_pos h.pos _)).mp hb

theorem floor_gap (h : Large n) {a b : ℝ} (hab : 4/200000 ≤ b-a)
    {k : ℕ} (hk : k ≤ 1000) :
    k*(rounds n)^4*Sparse.cutoff a n ≤ Sparse.cutoff b n := by
  apply Nat.le_floor
  push_cast
  have hh : (k:ℝ) ≤ 1000 := by exact_mod_cast hk
  have hm : (Sparse.cutoff a n:ℝ) ≤ (n:ℝ)^a := Nat.floor_le (by positivity)
  calc
    _ ≤ 1000*(4*log (n:ℝ))^4*(n:ℝ)^a := by gcongr; exact round_bound h
    _ ≤ 1000000*log (n:ℝ)^4*(n:ℝ)^a := by
      rw [mul_pow,←mul_assoc]
      gcongr
      norm_num
    _ ≤ _ := four h hab

theorem budget (h : Large n) : Budget n (Deep.exponent n) := by
  have mp : 1 ≤ cutoff n := (Nat.one_le_floor_iff _).mpr (one_le_rpow h.one (by norm_num))
  have ml : (cutoff n:ℝ) ≤ (n:ℝ)^(1/2-3/100000:ℝ) := Nat.floor_le (by positivity)
  have lg := log_nonneg h.one
  have dp : 1 ≤ rounds n := Nat.succ_pos _
  have h1 : 1 ≤ (rounds n:ℝ)^3*(cutoff n:ℝ) := by
    exact_mod_cast Nat.mul_pos (Nat.pow_pos dp) mp
  have hcoeff : (Deep.exponent n:ℝ)+4 ≤ 16*(rounds n:ℝ)^3*(cutoff n:ℝ) := by
    unfold Deep.exponent cost
    push_cast
    linarith
  have hd := round_bound h
  have he := four h (by norm_num : (4:ℝ)/200000 ≤ 1/2-(1/2-3/100000))
  rw [← sqrt_eq_rpow] at he
  unfold Budget
  calc
    _ ≤ (16*(4*log (n:ℝ))^3*(n:ℝ)^(1/2-3/100000:ℝ))*log n := by
      apply mul_le_mul_of_nonneg_right _ lg
      exact hcoeff.trans (by gcongr)
    _ = 1024*log (n:ℝ)^4*(n:ℝ)^(1/2-3/100000:ℝ) := by ring
    _ ≤ _ := by linarith [mul_le_mul_of_nonneg_right constants.1 (sqrt_nonneg (n:ℝ)),
      show 0 ≤ log (n:ℝ)^4*(n:ℝ)^(1/2-3/100000:ℝ) by positivity]

end
end A002956.Trim
