import BalancedRate

/-! # Truncation error compared with the arithmetic lower bound -/
namespace A002956.Joint
open Real Filter PolarEnvelope

theorem profile_scale {s n : ℕ} (hn : s^3 ≤ n) :
    √(s:ℝ) * X s ≤ X n := by
  calc
    _ = X (s^3) := by
      unfold X
      rw [Nat.cast_pow, pow_succ, sqrt_mul (sq_nonneg _), sqrt_sq (by positivity),
        sqrt_mul (Nat.cast_nonneg s)]
    _ ≤ X n := sqrt_le_sqrt (sqrt_le_sqrt (by exact_mod_cast hn))

/-- Each extra block of s coefficients saves a factor of order s^(-s/4). -/
theorem profile_blocks {C : ℝ} (hC : 0 ≤ C) (d : ℕ) {s n : ℕ} (hs : 0 < s)
    (hn : s^3 ≤ n) :
    (C * √(↑((d+1)*s) : ℝ))^((d+1)*s) / (X n)^(d*s) ≤
      (48 * (C * √(↑(d+1) : ℝ))^(d+1) / (X s)^d)^s *
        ((1/48:ℝ)*√(s:ℝ))^s := by
  have hx : 0 < X s := by unfold X; positivity
  rw [pow_mul, pow_mul, ← div_pow, ← mul_pow]
  apply pow_le_pow_left₀ (by unfold X; positivity)
  refine (div_le_div_of_nonneg_left (by positivity) (by positivity)
    (pow_le_pow_left₀ (by positivity) (profile_scale hn) d)).trans_eq ?_
  rw [Nat.cast_mul, sqrt_mul (Nat.cast_nonneg _), ← mul_assoc, mul_pow, mul_pow,
    pow_succ (√(s:ℝ)) d]
  have h : 0 < √(s:ℝ) := by positivity
  field_simp
  ring

theorem profile_rate {C ε : ℝ} (hC : 0 ≤ C) (hε : 0 < ε) :
    ∀ᶠ s : ℕ in atTop, ∀ n : ℕ, s^3 ≤ n →
      (C * √(↑(2*s) : ℝ))^(2*s) / (X n)^s ≤ ε^s * ((1/48:ℝ)*√(s:ℝ))^s := by
  have ht : Tendsto (fun s : ℕ => √(s:ℝ)) atTop atTop := by
    simp only [sqrt_eq_rpow]
    exact (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/2)).comp tendsto_natCast_atTop_atTop
  have hx : Tendsto X atTop atTop := by
    unfold X
    simp_rw [sqrt_eq_rpow]
    exact (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/2)).comp
      (by simpa only [sqrt_eq_rpow] using ht)
  filter_upwards [eventually_gt_atTop 0,
    (hx.const_div_atTop (48 * (C * √(↑(1+1:ℕ) : ℝ))^(1+1:ℕ))).eventually_lt_const hε]
    with s hs hs'
  intro n hn
  have h := profile_blocks hC 1 hs hn
  rw [one_mul, pow_one] at h
  exact h.trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (by unfold X; positivity) hs'.le _) (by positivity))

end A002956.Joint
