import Mathlib.Data.Real.Pi.Bounds
import A002956.Profiles
import A002956.Coefficient

namespace A002956.GeometricSieve
open Filter Real Elementary Descent LiftedParts
noncomputable section

/-- On any fixed geometric window the kernel, the small partition, and
the saddle displacement together cost at most four times its width. -/
theorem profile_estimate {δ : ℝ} (hd : 0<δ) :
    ∀ᶠ n : ℕ in atTop, ∀ g b : ℕ, 0<g → (g:ℝ)*(1+b) ≤ δ*√n →
      (Nat.card (Profile g b):ℝ) * exp ((b:ℝ) * Euler.t n g) ≤ exp (4*δ*√n) := by
  have ht : Tendsto (fun n : ℕ => √(n:ℝ)) atTop atTop :=
    by
      apply tendsto_atTop.2
      intro x
      filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (x^2))] with n hn
      exact Real.le_sqrt_of_sq_le hn
  filter_upwards [ht.eventually (eventually_ge_atTop (64/δ)),
    ht.eventually (eventually_ge_atTop 4)] with n h₁ h₂
  intro g b hg hw
  let W := δ*√(n:ℝ)
  change (g:ℝ)*(1+b) ≤ W at hw
  have hW : 64 ≤ W := by rw [show W = √(n:ℝ)*δ by unfold W; ring]; exact (div_le_iff₀ hd).mp h₁
  have hg' : (g:ℝ) ≤ W := by linarith [show 0 ≤ (g:ℝ)*b by positivity]
  have hgb : (g:ℝ)*b ≤ W := by linarith [Nat.cast_nonneg (α:=ℝ) g]
  have hc : c ≤ 4 := by
    have h₂ : √24 ≤ 5 := by norm_num [Real.sqrt_le_iff]
    unfold c
    linarith [mul_le_mul Real.pi_lt_four.le h₂ (Real.sqrt_nonneg _) (by norm_num)]
  have hs : √↑(g*b) ≤ W/8 := by
    rw [sqrt_le_iff,Nat.cast_mul]
    exact ⟨by linarith,by nlinarith⟩
  have hpart : c*√↑(g*b) ≤ W/2 := by
    linarith [mul_le_mul_of_nonneg_right hc (Real.sqrt_nonneg (↑(g*b):ℝ))]
  have hshift : (b:ℝ)*Euler.t n g ≤ W/2 := by
    rw [Euler.t, ← mul_div_assoc,div_le_iff₀ (by linarith : 0 < √(n:ℝ))]
    linarith [mul_le_mul_of_nonneg_right hc (show 0≤(g:ℝ)*b by positivity),
      mul_le_mul_of_nonneg_left h₂ (show 0≤W by linarith)]
  have hker : (g:ℝ)*log 4 ≤ 3*W := by
    linarith [mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<4))
      (Nat.cast_nonneg (α:=ℝ) g)]
  rw [profile_card,Nat.cast_mul]
  refine (mul_le_mul_of_nonneg_right (mul_le_mul
    (show (Nat.card (KernelCode g):ℝ) ≤ (4:ℝ)^g by exact_mod_cast kernel_card g)
    (Euler.coefficient_simple hg b) (by positivity) (by positivity)) (exp_pos _).le).trans ?_
  unfold Z
  rw [show (4:ℝ)^g = exp (g*log 4) by rw [exp_nat_mul,exp_log (by norm_num)],
    ←exp_add,←exp_add,exp_le_exp]
  unfold W at *
  linarith

end
end A002956.GeometricSieve
