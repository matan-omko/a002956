import A002956.DeepSieve
import A002956.TrimFarPair
import Mathlib.Data.Complex.ExponentialBounds

namespace A002956.Trim.Core
open Deep.Saving
open Real Elementary Descent SieveRates
noncomputable section

private theorem constants : 1 ≤ c ∧ c ≤ 4 := by
  have hl : 4 ≤ √(24:ℝ) := by
    nlinarith [sq_sqrt (show (0:ℝ) ≤ 24 by norm_num), sqrt_nonneg (24:ℝ)]
  have hu : √(24:ℝ) ≤ 5 := by
    nlinarith [sq_sqrt (show (0:ℝ) ≤ 24 by norm_num)]
  unfold c
  constructor
  · nlinarith [one_le_pi_div_two]
  · nlinarith [pi_le_four,pi_pos]

private theorem exp_large {x : ℝ} (hx : 49/4 ≤ x) :
    68000 ≤ exp (x-1) ∧ 180000 ≤ exp x := by
  have hh : (27/10:ℝ) ≤ exp 1 := by linarith [exp_one_gt_d9]
  have hh' : (5/4:ℝ) ≤ exp (1/4) := by linarith [add_one_le_exp ((1:ℝ)/4)]
  constructor
  · apply le_trans _ (exp_le_exp.mpr (by linarith : (↑(11:ℕ):ℝ)*1+1/4 ≤ x-1))
    rw [exp_add,exp_nat_mul]
    apply le_trans _ (mul_le_mul (pow_le_pow_left₀ (by norm_num) hh 11) hh' (by norm_num) (by positivity))
    norm_num
  · apply le_trans _ (exp_le_exp.mpr (by linarith : (↑(12:ℕ):ℝ)*1+1/4 ≤ x))
    rw [exp_add,exp_nat_mul]
    apply le_trans _ (mul_le_mul (pow_le_pow_left₀ (by norm_num) hh 12) hh' (by norm_num) (by positivity))
    norm_num

/-- An explicit stretched-exponential saving in the failed-core term.
The logarithm here is natural. No eventual hypotheses are used. -/
theorem prepared_explicit {n : ℕ} (hn : 4900000 ≤ log (n:ℝ)) :
    Ready n ∧ (Near.failCount n (scrap n) (heights n):ℝ) ≤
      4 * exp (c*√n - (n:ℝ)^(1/2-1/200000:ℝ)/32) := by
  have hl : 0 < log (n:ℝ) := by linarith
  have hn1 := (log_pos_iff (Nat.cast_nonneg n)).mp hl
  have np : (0:ℝ)<n := by linarith
  let x := log (n:ℝ)/400000
  let t := exp x
  let A := (n:ℝ)^(1/2-1/100000:ℝ)
  let B := (n:ℝ)^(1/2-1/200000:ℝ)
  have hbig := exp_large (show 49/4 ≤ x by unfold x; linarith)
  have hA : 1 ≤ A := one_le_rpow hn1.le (by norm_num)
  have hB : 0 < B := by unfold B; positivity
  have ht : 1 ≤ t := by unfold t; linarith [hbig.2]
  have hBR : B*t = R n := by
    unfold B t x R
    rw [rpow_def_of_pos np,rpow_def_of_pos np,← exp_add]
    ring_nf
  have hRs : R n*t = √n := by
    unfold R t x
    rw [sqrt_eq_rpow,rpow_def_of_pos np,rpow_def_of_pos np,← exp_add]
    ring_nf
  have hAB : A*t^2 = B := by
    unfold A t x B
    rw [rpow_def_of_pos np,rpow_def_of_pos np,sq,← exp_add,← exp_add]
    ring_nf
  have hR : 0 < R n := by unfold R; positivity
  have hb : B ≤ R n := (le_mul_of_one_le_right hB.le ht).trans_eq hBR
  have hrs : R n ≤ √n := (le_mul_of_one_le_right hR.le ht).trans_eq hRs
  have hpay : 1024*A*log (n:ℝ) ≤ B := by
    have hxt : 2500*x ≤ t := by
      have hx : 49/4 ≤ x := by unfold x; linarith
      have h1 : (10000:ℝ) ≤ exp 10 := by
        have hev := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤27/10)
          (by linarith [exp_one_gt_d9] : (27/10:ℝ) ≤ exp 1) 10
        rw [←exp_nat_mul] at hev
        norm_num at hev
        linarith
      have h2 : x/4 ≤ exp (x-10) := by linarith [add_one_le_exp (x-10)]
      have he := mul_le_mul h1 h2 (by linarith) (exp_pos _).le
      rw [←exp_add,add_sub_cancel] at he
      unfold t; linarith
    have h1 : 1024*log (n:ℝ) ≤ t^2 := by
      have hu : (180000:ℝ) ≤ t := hbig.2
      have ht2 := mul_le_mul_of_nonneg_right hu (zero_le_one.trans ht)
      unfold x at hxt
      linarith only [ht,ht2,hxt]
    linarith only [hAB, mul_le_mul_of_nonneg_left h1 (zero_le_one.trans hA)]
  have hcharge : charge n ≤ B/32 := by
    have hs : (scrap n:ℝ) ≤ A := Nat.floor_le (by positivity)
    unfold charge
    push_cast
    linarith only [hpay,hl,mul_le_mul_of_nonneg_right hs hl.le, mul_le_mul_of_nonneg_right hA hl.le]
  have hroom : 36*R n ≤ n := by
    have hrs' : 36*R n ≤ √n := by
      have ht' : 36 ≤ t := by unfold t; linarith [hbig.2]
      linarith only [mul_le_mul_of_nonneg_left ht' hR.le,hRs]
    exact hrs'.trans (sqrt_le_iff.mpr ⟨np.le, by nlinarith only [hn1]⟩)
  have hsmall : (2:ℝ)^12*(c/2*12)*R n ≤ exp (-1)*√n := by
    rw [← hRs,mul_left_comm (exp _),mul_comm (R n)]
    have hl' : (2:ℝ)^12*(c/2*12) ≤ exp (-1)*t := by
      unfold t
      rw [← exp_add,show -1+x=x-1 by ring]
      linarith [hbig.1,c_tight]
    exact mul_le_mul_of_nonneg_right hl' hR.le
  have hdeep : B = R n ^ 2 / √n := by
    rw [eq_div_iff (by positivity),← hRs,mul_left_comm, hBR,sq]
  have hlim : B/8 ≤ (1/8)*R n ∧ B/8 ≤ c/8*√n ∧
      B/8 ≤ 1/c*√n ∧ B/8 ≤ c/8*((R n)^2/√n) := by
    refine ⟨by linarith only [hb],?_,?_,?_⟩
    · linarith only [hb,hrs,mul_le_mul_of_nonneg_right constants.1 (sqrt_nonneg (n:ℝ))]
    · rw [div_mul_eq_mul_div,one_mul,le_div_iff₀ c_pos]
      linarith only [hb,hrs,hB,mul_le_mul_of_nonneg_left constants.2 hB.le]
    · rw [← hdeep]
      linarith only [mul_le_mul_of_nonneg_right constants.1 hB.le]
  have hp : 0<n := by exact_mod_cast np
  obtain ⟨h1,h2,h3,h4⟩ := hlim
  have hc : charge n ≤ B/8 := by linarith only [hcharge,hB]
  have base : Ready n := ⟨hp,hroom,hsmall,hc.trans h1,hc.trans h2,hc.trans h3,hc.trans h4⟩
  let d := ⌊B/(16*log n)⌋₊
  have hd : (d:ℝ) ≤ B/(16*log n) := Nat.floor_le (by positivity)
  have hd' : B/(16*log n) < (d:ℝ)+1 := Nat.lt_floor_add_one _
  rw [le_div_iff₀ (by positivity)] at hd
  rw [div_lt_iff₀ (by positivity)] at hd'
  have hcost : budget d n ≤ B/8 := by
    unfold budget
    unfold charge at hcharge
    push_cast at hcharge ⊢
    linarith only [hd,hcharge,hB,hl]
  have hspan : B/32 ≤ (d:ℝ)*log n := by
    linarith only [hd',hpay,hl,mul_le_mul_of_nonneg_right hA hl.le]
  have prep : Prepared d n := ⟨base,hcost.trans h1,hcost.trans h2,hcost.trans h3,hcost.trans h4⟩
  refine ⟨base,?_⟩
  apply (fail_reduction prep).trans
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  change Z n / (n:ℝ)^d ≤ exp (c*√n-B/32)
  have hpow : (n:ℝ)^d = exp ((d:ℝ)*log n) := by rw [exp_nat_mul, exp_log np]
  rw [Z,hpow,← exp_sub,exp_le_exp]
  linarith only [hspan]

end
end A002956.Trim.Core
