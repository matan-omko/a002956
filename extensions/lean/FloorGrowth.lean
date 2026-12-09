import GevreyLower

/-! # The size of the information floor

The diagonal extraction bound loses only an exponential factor when
the linear recovery gap is replaced by the nonlinear arithmetic gap. -/
namespace A002956.Joint
open Real Minimax.A002956Result

theorem floor_gap {m : ℕ} (hm : 1 < m) :
    1/(m.totient:ℝ) ≤ (m:ℝ) * (1/(m.totient:ℝ) - (if m.Prime then 0 else 1/(m:ℝ))) := by
  have ht : 0 < (m.totient:ℝ) := by exact_mod_cast Nat.totient_pos.mpr (by omega : 0 < m)
  have hl : (m.totient:ℝ) + 1 ≤ (m:ℝ) := by exact_mod_cast Nat.totient_lt m hm
  have hm' : 0 < (m:ℝ) := by exact_mod_cast (by omega : 0 < m)
  rw [mul_sub, mul_one_div]
  split
  · rw [mul_zero,sub_zero]
    exact div_le_div_of_nonneg_right (by linarith) ht.le
  · rw [mul_one_div,div_self hm'.ne',le_sub_iff_add_le,show 1/(m.totient:ℝ) + 1 = (1+(m.totient:ℝ))/(m.totient:ℝ) by rw [add_div,div_self ht.ne'],
      add_comm (1:ℝ) (m.totient:ℝ)]
    exact div_le_div_of_nonneg_right hl ht.le

theorem floor_growth {s : ℕ} (hs : 0 < s) :
    (√(s:ℝ) / 48)^s ≤ sharp (s+1) := by
  let m := s+1
  have hm : 1 < m := by unfold m; omega
  have hd := diag_pos s
  have ht : 0 < (m.totient:ℝ) := by exact_mod_cast Nat.totient_pos.mpr (by omega : 0 < m)
  have hw := GevreyLower.coarse s
  rw [← Real.sqrt_eq_rpow] at hw
  have he : diag s * ((1/(m.totient:ℝ)) / 2^m.primeFactors.card) ≤ diag s * (1/(m.totient:ℝ)) :=
    mul_le_mul_of_nonneg_left (div_le_self (by positivity) (one_le_pow₀ (by norm_num))) hd.le
  have hf := mul_le_mul_of_nonneg_left (floor_gap hm) hd.le
  have hk : diag s * (1/(m.totient:ℝ)) ≤ 2*(m:ℝ) * sharp (s+1) := by
    apply hf.trans_eq
    change _ = 2*(m:ℝ) *
      (diag s * (1/(m.totient:ℝ) - (if m.Prime then 0 else 1/(m:ℝ)))/2)
    ring
  have hp : 0 ≤ sharp (s+1) :=
    nonneg_of_mul_nonneg_right ((show 0 ≤ diag s * (1/(m.totient:ℝ)) by positivity).trans hk)
      (by unfold m; positivity)
  have h4 : 2*(m:ℝ) ≤ (4:ℝ)^s := by
    rw [show (4:ℝ) = 2*2 by norm_num,mul_pow]
    have h₁ : (2:ℝ) ≤ 2^s := by
      simpa only [pow_one] using pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hs
    have h₂ : (m:ℝ) ≤ 2^s := by exact_mod_cast (Nat.lt_two_pow_self (n:=s))
    exact mul_le_mul h₁ h₂ (by positivity) (by positivity)
  rw [div_pow]
  apply (div_le_iff₀ (by positivity : 0 < (48:ℝ)^s)).mpr
  calc
    _ ≤ (√(m:ℝ))^s := pow_le_pow_left₀ (sqrt_nonneg _) (sqrt_le_sqrt (by exact_mod_cast Nat.le_succ s)) _
    _ ≤ _ := hw
    _ ≤ (12:ℝ)^s * (4^s * sharp (s+1)) :=
      mul_le_mul_of_nonneg_left (he.trans (hk.trans (mul_le_mul_of_nonneg_right h4 hp))) (by positivity)
    _ = _ := by rw [← mul_assoc, ← mul_pow, show (12:ℝ)*4 = 48 by norm_num, mul_comm]

end A002956.Joint
