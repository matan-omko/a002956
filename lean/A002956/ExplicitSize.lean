import A002956.WindowCertificate
import A002956.CoreExplicit
import Mathlib.Data.Complex.ExponentialBounds

namespace A002956.Explicit
open Real Elementary Descent SieveRates
noncomputable section
variable {n : ℕ}

def Large (n : ℕ) := 1000000000000 ≤ log (n:ℝ)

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

theorem log_bound (h : Large n) :
    10^20 * log (n:ℝ) ≤ (n:ℝ)^(1/1000000:ℝ) := by
  rw [rpow_def_of_pos h.pos]
  let y := log (n:ℝ) * (1/1000000)
  have hy : 1000000 ≤ y := by unfold Large at h; unfold y; linarith
  have ht : (2:ℝ)^100 ≤ exp 100 := by
    have he : (2:ℝ) ≤ exp 1 := by linarith [add_one_le_exp 1]
    apply (pow_le_pow_left₀ (by norm_num) he 100).trans
    rw [← exp_nat_mul]; norm_num
  have hs : y/2 ≤ exp (y-100) := by linarith [add_one_le_exp (y-100)]
  have hx := mul_le_mul ht hs (by linarith) (exp_pos _).le
  rw [← exp_add,add_sub_cancel] at hx
  unfold y at *
  linarith

theorem power (h : Large n) {a C : ℝ} (ha : 1/1000000 ≤ a) (hc : C ≤ 10^20) :
    C ≤ (n:ℝ)^a := by
  have l : 1 ≤ log (n:ℝ) := by unfold Large at h; linarith
  exact (hc.trans (le_mul_of_one_le_right (by norm_num) l)).trans
    ((log_bound h).trans (rpow_le_rpow_of_exponent_le h.one ha))

theorem gap (h : Large n) {a b C : ℝ} (hab : 1/1000000 ≤ b-a) (hc : C ≤ 10^20) :
    C*(n:ℝ)^a ≤ (n:ℝ)^b := by
  have hh := power h hab hc
  rw [rpow_sub h.pos] at hh
  exact (le_div_iff₀ (rpow_pos_of_pos h.pos _)).mp hh

theorem round_bound (h : Large n) :
    (rounds n:ℝ) ≤ 4*log (n:ℝ) := by
  have hl := log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2⁻¹)
  rw [log_inv] at hl
  exact (rounds_le h.two).trans
    (mul_le_mul_of_nonneg_right ((div_le_iff₀ (by linarith : 0 < log 2)).mpr (by linarith))
      (log_nonneg h.one))

theorem four (h : Large n) {a b : ℝ} (hab : 4/1000000 ≤ b-a) :
    100000 * log (n:ℝ)^4 * (n:ℝ)^a ≤ (n:ℝ)^b := by
  have hl := pow_le_pow_left₀ (mul_nonneg (by norm_num) (log_nonneg h.one)) (log_bound h) 4
  rw [mul_pow,← rpow_mul_natCast h.pos.le] at hl
  have ha : (1/1000000:ℝ)*(↑(4:ℕ)) ≤ b-a := by push_cast; linarith
  have hb := hl.trans (rpow_le_rpow_of_exponent_le h.one ha)
  rw [rpow_sub h.pos] at hb
  exact (le_div_iff₀ (rpow_pos_of_pos h.pos _)).mp
    ((mul_le_mul_of_nonneg_right (by norm_num) (by positivity)).trans hb)

theorem floor_gap (h : Large n) {a b : ℝ} (hab : 4/1000000 ≤ b-a)
    {k : ℕ} (hk : k ≤ 100) :
    k*(rounds n)^4*Sparse.cutoff a n ≤ Sparse.cutoff b n := by
  apply Nat.le_floor
  push_cast
  have hh : (k:ℝ) ≤ 100 := by exact_mod_cast hk
  have hm : (Sparse.cutoff a n:ℝ) ≤ (n:ℝ)^a := Nat.floor_le (by positivity)
  calc
    _ ≤ 100*(4*log (n:ℝ))^4*(n:ℝ)^a := by gcongr; exact round_bound h
    _ ≤ 100000*log (n:ℝ)^4*(n:ℝ)^a := by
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
  have he := four h (by norm_num : (4:ℝ)/1000000 ≤ 1/2-(1/2-3/100000))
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
end A002956.Explicit
