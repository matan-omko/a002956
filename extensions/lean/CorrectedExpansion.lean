import PositiveCorrection
import A002956.PowerPolynomial

/-! # Corrected expansion from the full and principal estimates

The two input estimates use the same retained cap products. Their
difference isolates the explicit, nonnegative secondary contribution.
-/

namespace A002956.Correction
noncomputable section

theorem correction_bound {m n : ℕ} {T B₁ B₂ : ℝ}
    (hfull : |Power.normalized n - full m n| ≤ B₁)
    (hmain : |principal m n - T| ≤ B₂) :
    |Power.normalized n - T - secondary m n| ≤ B₁+B₂ := by
  rw [split] at hfull
  rw [show Power.normalized n - T - secondary m n =
    (Power.normalized n - (principal m n + secondary m n)) + (principal m n - T) by ring]
  exact (abs_add_le _ _).trans (add_le_add hfull hmain)

theorem corrected {p : ℕ → ℕ → ℝ} {m n : ℕ} {C x : ℝ}
    (hm : 0 < m) (hC : 0 ≤ C) (hx : 0 ≤ x)
    (hfull : |Power.normalized n - full m n| ≤ (C*x)^m)
    (hmain : |principal m n - Power.trunc (Power.C p) (m-1) n| ≤ (C*x)^m) :
    |Power.normalized n - Power.trunc (Power.C p) (m-1) n - secondary m n| ≤ (2*C*x)^m := by
  apply (correction_bound hfull hmain).trans
  rw [mul_assoc, mul_pow (2:ℝ), ← two_mul]
  exact mul_le_mul_of_nonneg_right (le_self_pow₀ (by norm_num : (1:ℝ) ≤ 2) hm.ne') (by positivity)

theorem corrected_exp {p : ℕ → ℕ → ℝ} {m n : ℕ} {ξ : ℝ}
    (hlog : Real.log 2 ≤ ξ*Real.sqrt n/2)
    (hfull : |Power.normalized n - full m n| ≤ Real.exp (-ξ*Real.sqrt n))
    (hmain : |principal m n - Power.trunc (Power.C p) (m-1) n| ≤ Real.exp (-ξ*Real.sqrt n)) :
    |Power.normalized n - Power.trunc (Power.C p) (m-1) n - secondary m n| ≤
      Real.exp (-(ξ/2)*Real.sqrt n) := by
  apply (correction_bound hfull hmain).trans
  rw [← two_mul, show -(ξ/2)*Real.sqrt n = ξ*Real.sqrt n/2 + (-ξ*Real.sqrt n) by ring,
    Real.exp_add]
  exact mul_le_mul_of_nonneg_right ((Real.log_le_iff_le_exp (by norm_num)).mp hlog) (by positivity)

end
end A002956.Correction
