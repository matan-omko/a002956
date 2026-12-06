import A002956.Effective
import A002956.Leading

namespace A002956.Effective
open Real Leading Elementary
noncomputable section

variable {n d : ℕ}

/-- The leading scale absorbs the polynomial loss in the sieve. -/
theorem index_power_of_log [NeZero n] (hn : 16 ≤ n)
    (h : 16 * (((d:ℝ)+3)*log n+1) ≤ √(√n)) :
    (n.totient:ℝ)*(partitions 1 n:ℝ) - main n / (n:ℝ)^d ≤ (indexOne n:ℝ) := by
  have hn' : (16:ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0:ℝ)<n := by linarith
  let k := ⌈((d:ℝ)+3)*log n⌉₊
  have hk : 1 ≤ k := Nat.ceil_pos.mpr (mul_pos (by positivity) (log_pos (by linarith)))
  have hkn : (16*k)^4 ≤ n := by
    have hh : 16*(k:ℝ) ≤ √(√n) := by
      have he : (k:ℝ) < ((d:ℝ)+3)*log n+1 :=
        Nat.ceil_lt_add_one (mul_nonneg (by positivity) (log_nonneg (by linarith)))
      linarith
    have ht := pow_le_pow_left₀ (by positivity) hh 4
    rw [show (4:ℕ)=2*2 by decide,pow_mul (√(√n)),Real.sq_sqrt (by positivity),
      Real.sq_sqrt hn0.le] at ht
    exact_mod_cast ht
  apply le_trans _ (lower_index hk hkn)
  rw [mul_sub]
  apply sub_le_sub_left
  have hne : exp (k:ℝ) ≥ (n:ℝ)^(d+3) := by
    have hh : exp (((d:ℝ)+3)*log n) ≤ exp k := Real.exp_le_exp.mpr (Nat.le_ceil (((d:ℝ)+3)*log n))
    rw [show (d:ℝ)+3 = ↑(d+3:ℕ) by push_cast; rfl,exp_nat_mul,exp_log hn0] at hh
    exact hh
  have he : π*√(2*(n:ℝ)/3) = c*√n := by
    rw [show 2*(n:ℝ)/3 = 24*(n:ℝ)/6^2 by ring,Real.sqrt_div (by positivity),
      Real.sqrt_sq (by norm_num),Real.sqrt_mul (by norm_num)]
    unfold c
    ring
  have hp : ((n:ℝ)+1)*(4*√3) ≤ (n:ℝ)^2 := by
    have ht : √3 ≤ (2:ℝ) := Real.sqrt_le_iff.mpr ⟨by norm_num,by norm_num⟩
    nlinarith [mul_le_mul_of_nonneg_left ht (show 0≤(n:ℝ)+1 by positivity)]
  rw [main,he,exp_sub,← mul_div_assoc,← mul_div_assoc,div_div]
  apply (div_le_div_of_nonneg_left (by positivity) (by positivity) hne).trans
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  convert mul_le_mul_of_nonneg_left hp
    (show 0 ≤ (n.totient:ℝ)*exp (c*√n)*(n:ℝ)^(d+1) by positivity) using 1 <;> ring

/-- A threshold depending only on the requested power. -/
theorem index_power [NeZero n] (d : ℕ)
    (h : (128*((d:ℝ)+3)*log (128*((d:ℝ)+3)))^4 ≤ n) :
    (n.totient:ℝ)*(partitions 1 n:ℝ) - main n / (n:ℝ)^d ≤ (indexOne n:ℝ) := by
  let D := (d:ℝ)+3
  let B := 128*D
  let y := √(√(n:ℝ))
  have hD : 3 ≤ D := by unfold D; simp
  have hB : 384 ≤ B := by unfold B; linarith
  have hb : 0<B := by linarith
  have hl : 1 ≤ log B := by
    rw [Real.le_log_iff_exp_le hb]
    linarith [Real.exp_one_lt_d9]
  have hy : B*log B ≤ y := by
    unfold y
    rw [Real.le_sqrt (by positivity) (by positivity),Real.le_sqrt (by positivity) (by positivity)]
    rw [← pow_mul]
    exact h
  have hy' : 384 ≤ y := by nlinarith
  have hyp : 0<y := by linarith
  have hn : y^4 = (n:ℝ) := by
    unfold y
    rw [show (4:ℕ)=2*2 by decide,pow_mul,Real.sq_sqrt (by positivity),Real.sq_sqrt (by positivity)]
  have h16 : 16 ≤ n := by
    have hh := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤384) hy' 4
    rw [hn] at hh
    exact_mod_cast (show (16:ℝ)≤n by linarith)
  apply index_power_of_log h16
  have ht := Real.log_le_sub_one_of_pos (div_pos hyp hb)
  rw [Real.log_div hyp.ne' hb.ne',le_sub_iff_add_le,le_div_iff₀ hb] at ht
  have hnlog : log n = 4 * log y := by rw [← hn,Real.log_pow]; norm_num
  rw [hnlog]
  change 16*(D*(4*log y)+1) ≤ y
  unfold B at ht hy
  linarith

/-- A two-sided error bound on the number of distinct unit images. -/
theorem excess_power [NeZero n] (d : ℕ)
    (h : (128*((d:ℝ)+3)*log (128*((d:ℝ)+3)))^4 ≤ n) :
    (n.totient:ℝ)*(partitions 1 n:ℝ) - indexOne n ∈ Set.Icc 0 (main n / (n:ℝ)^d) := by
  refine ⟨sub_nonneg.mpr ?_,sub_le_comm.mp (index_power d h)⟩
  exact_mod_cast (indexOne_bounds n).2

theorem lower_power_of_log (hn : 16 ≤ n)
    (h : 16 * (((d:ℝ)+3)*log n+1) ≤ √(√n)) :
    (n.totient:ℝ)*(partitions 1 n:ℝ) - main n / (n:ℝ)^d ≤ (a n:ℝ) := by
  letI : NeZero n := ⟨by omega⟩
  exact (index_power_of_log hn h).trans (Nat.cast_le.mpr (indexOne_bounds n).1)

theorem lower_power (d : ℕ)
    (h : (128*((d:ℝ)+3)*log (128*((d:ℝ)+3)))^4 ≤ n) :
    (n.totient:ℝ)*(partitions 1 n:ℝ) - main n / (n:ℝ)^d ≤ (a n:ℝ) := by
  have hp : 0 < log (128*((d:ℝ)+3)) := log_pos (by linarith [(Nat.cast_nonneg d : (0:ℝ) ≤ d)])
  have hn : (0:ℝ)<n := lt_of_lt_of_le (by positivity) h
  letI : NeZero n := ⟨Nat.ne_of_gt (by exact_mod_cast hn)⟩
  exact (index_power d h).trans (Nat.cast_le.mpr (indexOne_bounds n).1)

end
end A002956.Effective
