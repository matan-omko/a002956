import A002956.TrimReady
import Mathlib.Data.Complex.ExponentialBounds

namespace A002956.Trim
open Real Descent Shape

set_option exponentiation.threshold 100001 in
/-- This is an obstruction to the certificate, not to the underlying asymptotic inequality. -/
theorem ready_decimal {ℓ n : ℕ} (h : Ready ℓ n) :
    10^400000 ≤ n := by
  obtain ⟨t,ht⟩ := h.numeric
  rw [show (400000:ℕ) = 4*100000 by decide, pow_mul]
  exact (Nat.pow_le_pow_left (show 10^4 ≤ t from ht.big) 100000).trans ht.lower

private theorem endpoint :
    exp ((4891820:ℝ)/100000) < 4.999999 * (4891820/0.693147181)^3 := by
  have he : exp ((9182:ℝ)/10000) ≤ 2.504777732 := by
    apply (exp_bound' (by norm_num : (0:ℝ) ≤ 9182/10000) (by norm_num) (n:=14) (by decide)).trans
    norm_num [Finset.sum_range_succ,Nat.factorial]
  rw [show (4891820:ℝ)/100000=↑(48:ℕ)*1+9182/10000 by norm_num,exp_add,exp_nat_mul]
  apply lt_of_le_of_lt (mul_le_mul (pow_le_pow_left₀ (exp_pos 1).le exp_one_lt_d9.le 48)
    he (exp_pos _).le (by positivity))
  norm_num

private theorem separation {x : ℝ} (hl : 400000 ≤ x)
    (hr : 4.999999 * (x / 0.693147181)^3 ≤ exp (x/100000)) :
    4891820 < x := by
  have hp : 0<x := by linarith
  by_contra! hu
  have ha := (exp_lt_exp.mp (show exp ((4891820:ℝ)/100000) <
      exp (log (4.999999 * (4891820/0.693147181)^3)) by
    rw [exp_log (by norm_num)]; exact endpoint))
  have hb := log_le_log (by positivity) hr
  rw [log_exp,log_mul (by norm_num) (by positivity),log_pow,
    log_div hp.ne' (by norm_num)] at hb
  rw [log_mul (by norm_num) (by positivity),log_pow,
    log_div (by norm_num) (by norm_num)] at ha
  have hlog := log_le_sub_one_of_pos (show 0 < 4891820/x by positivity)
  rw [log_div (by norm_num) hp.ne'] at hlog
  have hgap : 4891820/x-1 ≤ (4891820-x)/400000 := by
    rw [sub_le_iff_le_add,div_le_iff₀ hp]
    nlinarith only [mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr hl)]
  push_cast at ha hb
  linarith only [ha,hb,hlog,hgap,hu]

private theorem crude {ℓ n : ℕ} (h : Ready ℓ n) :
    400000 ≤ log (n:ℝ) := by
  have h10 : (1:ℝ) ≤ log 10 := (le_log_iff_exp_le (by norm_num)).mpr
    (by linarith [exp_one_lt_d9])
  have hh := log_le_log (show (0:ℝ)<↑((10:ℕ)^400000) by positivity)
    (Nat.cast_le.mpr (ready_decimal h))
  rw [Nat.cast_pow,log_pow] at hh
  push_cast at hh
  linarith only [hh,h10]

private theorem lose_floor {r s : ℝ} (hr : r < s+1) (hs : 100000000 ≤ s) :
    4.999999 * r ≤ 5 * s := by
  rw [show (4.999999:ℝ) = 4999999/1000000 by norm_num]
  linarith only [hr,hs]

set_option exponentiation.threshold 50000 in
private theorem room_exp {ℓ n : ℕ} (h : Ready ℓ n) :
    4.999999 * (rounds n:ℝ)^3 ≤ exp (log (n:ℝ)/100000) := by
  obtain ⟨t,ht⟩ := h.numeric
  have hb : 100000000 ≤ narrow n := by
    exact (show 100000000 ≤ t^2 by
      exact (Nat.pow_le_pow_left ht.big 2)).trans
      ((Nat.pow_le_pow_right (by have := ht.big; omega : 0 < t) (by decide : 2 ≤ 49996)).trans ht.narrow_le)
  have hn : 0 < (n:ℝ) := by exact_mod_cast (show 0<n by have := h.shape.large; omega)
  have hbr : (100000000:ℝ) ≤ narrow n := by exact_mod_cast hb
  let a : ℝ := 1/2-4/100000
  have hu : (n:ℝ)^a < (narrow n:ℝ)+1 := Nat.lt_floor_add_one _
  have ht' : 4.999999 * (n:ℝ)^a ≤ 5 * narrow n := lose_floor hu hbr
  have hs : (5:ℝ)*(rounds n:ℝ)^3*narrow n ≤ (SieveRates.cutoff n:ℝ) :=
    by exact_mod_cast h.shape.room
  have hcut : (SieveRates.cutoff n:ℝ) ≤ (n:ℝ)^(1/2-3/100000:ℝ) :=
    Nat.floor_le (by positivity)
  apply le_of_mul_le_mul_right _ (rpow_pos_of_pos hn a)
  calc
    _ = 4.999999 * (n:ℝ)^a * (rounds n:ℝ)^3 := by ring
    _ ≤ 5 * (narrow n:ℝ) * (rounds n:ℝ)^3 :=
      mul_le_mul_of_nonneg_right ht' (by positivity)
    _ ≤ (n:ℝ)^(1/2-3/100000:ℝ) := by rw [mul_right_comm]; exact hs.trans hcut
    _ = _ := by
      rw [show (1/2-3/100000:ℝ)=1/100000+a by unfold a; norm_num,
        rpow_add hn,rpow_def_of_pos hn (1/100000)]
      ring_nf

/-- The room test forces over two million decimal digits, at every depth. -/
theorem ready_barrier {ℓ n : ℕ} (h : Ready ℓ n) :
    4891820 < log (n:ℝ) := by
  have hl := crude h
  have hn : 0 < (n:ℝ) := by exact_mod_cast (show 0<n by have := h.shape.large; omega)
  have hd := log_le_log hn (Nat.cast_le.mpr (rounds_ok n).le)
  rw [Nat.cast_pow, log_pow] at hd
  push_cast at hd
  have hr : log (n:ℝ) / 0.693147181 ≤ (rounds n:ℝ) := by
    rw [div_le_iff₀ (by norm_num)]
    exact hd.trans (mul_le_mul_of_nonneg_left (by linarith [log_two_lt_d9]) (by positivity))
  apply separation hl
  exact le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀
    (div_nonneg (by linarith only [hl]) (by norm_num)) hr 3) (by norm_num)) (room_exp h)

end A002956.Trim
