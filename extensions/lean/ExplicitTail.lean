import Floor
import FloorGrowth
import Unconditional

/-! # An explicit last index for the finite minimax approximation -/
namespace A002956.Joint
open Real Filter PolarEnvelope Minimax.A002956Result
open scoped Topology

private theorem next_bound {F : ℕ → ℝ} {L : ℝ} (hn : ∀ s, 0 ≤ F s)
    (ht : Tendsto (fun s : ℕ => √(log (s:ℝ)) / s * F s ^ ((s:ℝ)⁻¹)) atTop (𝓝 L)) :
    ∀ᶠ s : ℕ in atTop, F (s+1) ≤ ((s:ℝ)/48)^s := by
  have hl : Tendsto (fun s : ℕ => √(log (s:ℝ))) atTop atTop := by
    simp only [sqrt_eq_rpow]
    exact (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/2)).comp
      (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  have hr : Tendsto (fun s : ℕ => F s ^ ((s:ℝ)⁻¹) / s) atTop (𝓝 0) := by
    refine (ht.div_atTop hl).congr' ?_
    filter_upwards [eventually_gt_atTop 1] with s hs
    have hp := sqrt_pos.mpr (log_pos (show 1 < (s:ℝ) by exact_mod_cast hs))
    field_simp
    ring
  filter_upwards [eventually_gt_atTop 0, (tendsto_add_atTop_nat 1).eventually
    (hr.eventually_lt_const (by norm_num : (0:ℝ) < 1/192))] with s hs h
  have hs' : 1 ≤ (s:ℝ) := by exact_mod_cast hs
  have hu := (div_lt_iff₀ (by positivity)).mp h
  have hu' : F (s+1) ^ ((↑(s+1) : ℝ)⁻¹) ≤ (s:ℝ)/96 := by
    push_cast at hu ⊢
    linarith
  have hh := pow_le_pow_left₀ (rpow_nonneg (hn _) _) hu' (s+1)
  rw [Real.rpow_inv_natCast_pow (hn _) (Nat.succ_ne_zero _), pow_succ] at hh
  have h₂ : (s:ℝ) ≤ 2^s := by exact_mod_cast (Nat.lt_two_pow_self (n:=s)).le
  refine hh.trans ((mul_le_mul_of_nonneg_left
    (show (s:ℝ)/96 ≤ 2^s by linarith) (by positivity : 0 ≤ ((s:ℝ)/96)^s)).trans_eq ?_)
  rw [← mul_pow, show (s:ℝ)/96 * 2 = (s:ℝ)/48 by ring]

private theorem late_point {s n : ℕ} {z r : ℝ} (hs : 0 < s) (hn : s^(4*s) ≤ n)
    (hr : (√(s:ℝ)/48)^s ≤ r) (hz : |z * X n| ≤ ((s:ℝ)/48)^s) :
    |z| ≤ (√(s:ℝ))⁻¹ ^ s * r := by
  have hx : (s:ℝ)^s ≤ X n := by
    rw [X, Real.le_sqrt (by positivity) (by positivity), Real.le_sqrt (by positivity)
      (by positivity), ← pow_mul, ← pow_mul, show s*(2*2) = 4*s by ring]
    exact_mod_cast hn
  have hp : 0 < X n := (by positivity : 0 < (s:ℝ)^s).trans_le hx
  rw [abs_mul, abs_of_pos hp] at hz
  have hr0 : 0 ≤ r := (by positivity : 0 ≤ (√(s:ℝ)/48)^s).trans hr
  apply le_of_mul_le_mul_right _ hp
  refine hz.trans (le_trans ?_ (mul_le_mul
    (mul_le_mul_of_nonneg_left hr (by positivity)) hx (by positivity) (by positivity)))
  rw [← mul_pow, ← mul_pow, show (√(s:ℝ))⁻¹ * (√(s:ℝ)/48) * s = (s:ℝ)/48 by
    have : 0 < √(s:ℝ) := by positivity
    field_simp]

/-- The late-tail estimate before comparison with the arithmetic floor. -/
theorem explicit_late_base :
    ∀ᶠ s : ℕ in atTop, ∀ n : ℕ, s^(4*s) ≤ n →
      |Z s n - Power.C Minimax.A002956Result.rows s n| ≤
        (√(s:ℝ))⁻¹ ^ s * (√(s:ℝ)/48)^s := by
  have hb := next_bound (F:=maxError scaledResidual) (fun s => (abs_nonneg _).trans (Z_le_H s 1))
    ArithmeticLaw.sharp_uniform_type.2
  filter_upwards [hb, eventually_gt_atTop 0] with s h hs n hn
  have hn' : 0 < n := (by positivity : 0 < s^(4*s)).trans_le hn
  apply late_point hs hn le_rfl
  rw [Z_step s hn']
  exact (Z_le_H _ _).trans h

theorem explicit_late :
    ∀ᶠ s : ℕ in atTop, ∀ n : ℕ, s^(4*s) ≤ n →
      |Z s n - Power.C Minimax.A002956Result.rows s n| ≤
        (√(s:ℝ))⁻¹ ^ s * sharp (s+1) := by
  filter_upwards [explicit_late_base, eventually_gt_atTop 0] with s h hs n hn
  exact (h n hn).trans (mul_le_mul_of_nonneg_left (floor_growth hs) (by positivity))

end A002956.Joint
