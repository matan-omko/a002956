import RetainedLimit
import WindowBound
import SharpLaw
import A002956.PowerPolynomial

/-! Exponential accuracy is preserved on dividing by the leading term.
Both polynomial factors and the big-O constant are absorbed in the exponent. -/
namespace A002956.Correction
open Filter Asymptotics Real Descent GeometricSieve
noncomputable section

private theorem main_lower {n : ℕ} (hn : 0 < n) :
    Z n ≤ Leading.main n * (4*√3*n) := by
  have ht : 1 ≤ (n.totient:ℝ) := by exact_mod_cast Nat.totient_pos.mpr hn
  have h : π*√(2*(n:ℝ)/3) = Elementary.c*√(n:ℝ) := by
    rw [show 2*(n:ℝ)/3 = 24*(n:ℝ)/6^2 by ring,Real.sqrt_div (by positivity),
      Real.sqrt_sq (by norm_num),Real.sqrt_mul (by norm_num)]
    unfold Elementary.c
    ring
  rw [Leading.main,h,div_mul_cancel₀ _ (by positivity)]
  exact le_mul_of_one_le_left (zpos n).le ht

theorem normalize_exponential {f : ℕ → ℝ} {η : ℝ} (he : 0 < η)
    (h : (fun n => actual n - Leading.main n * f n) =O[atTop]
      (fun n : ℕ => Z n * exp (-(η*√n)))) :
    ∀ᶠ n : ℕ in atTop, |Power.normalized n - f n| ≤ exp (-(η/2)*√(n:ℝ)) := by
  obtain ⟨C,hC⟩ := isBigO_iff.mp h
  filter_upwards [hC,eventually_gt_atTop 0,
    (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually (eventually_ge_atTop (|C| *(4*√3))),
    SieveRates.log_gap (by norm_num : (0:ℝ)<1/2) (show 0<η/4 by positivity)] with n h₁ hn h₂ h₃
  rw [← Real.sqrt_eq_rpow] at h₃
  have ht : 0 < (n.totient:ℝ) := by exact_mod_cast Nat.totient_pos.mpr hn
  have hm : 0 < Leading.main n := by unfold Leading.main; positivity
  have hZ := zpos n
  rw [Real.norm_eq_abs,Real.norm_of_nonneg (by positivity)] at h₁
  rw [Power.normalized,div_sub' hm.ne',abs_div,abs_of_pos hm,div_le_iff₀ hm]
  apply h₁.trans
  have hx : |C| *(4*√3*n) ≤ exp (η/2 * √(n:ℝ)) := by
    calc
      _ ≤ (n:ℝ)*n := by rw [←mul_assoc]; exact mul_le_mul_of_nonneg_right h₂ (by positivity)
      _ = exp (log (n:ℝ)+log (n:ℝ)) := by rw [exp_add,exp_log (by positivity)]
      _ ≤ _ := exp_monotone (by linarith)
  calc
    _ ≤ |C| * (Leading.main n * (4*√3*n) * exp (-(η*√n))) := by
      exact mul_le_mul (le_abs_self C)
        (mul_le_mul_of_nonneg_right (main_lower hn) (by positivity)) (by positivity) (abs_nonneg C)
    _ = (|C| *(4*√3*n)) * exp (-(η*√n)) * Leading.main n := by ring
    _ ≤ exp (η/2 * √(n:ℝ)) * exp (-(η*√n)) * Leading.main n := by gcongr
    _ = _ := by rw [← exp_add]; ring_nf

theorem full_exponential_of_transfer
    (ht : ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ →
      ∃ η : ℝ, 0 < η ∧ (fun n : ℕ => (retained ⌊δ * √(n:ℝ)⌋₊ n : ℝ) -
        Leading.main n * W ⌊δ * √(n:ℝ)⌋₊ n) =O[atTop]
        (fun n : ℕ => Z n * exp (-(η*√n)))) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ →
      ∃ ξ : ℝ, 0 < ξ ∧ ∀ᶠ n : ℕ in atTop,
        |Power.normalized n - full ⌊δ * √(n:ℝ)⌋₊ n| ≤ exp (-ξ*√(n:ℝ)) := by
  obtain ⟨u,hu,h⟩ := retained_estimate
  obtain ⟨v,hv,k⟩ := ht
  refine ⟨min (min u v) (1/10000000), by positivity, fun δ hd hδ => ?_⟩
  obtain ⟨hδ',hδ''⟩ := le_min_iff.mp hδ
  obtain ⟨a,ha,h₁⟩ := h δ hd (le_min_iff.mp hδ').1
  obtain ⟨b,hb,h₂⟩ := k δ hd (le_min_iff.mp hδ').2
  have ht' := (h₁.trans (slower (min_le_left a b))).add (h₂.trans (slower (min_le_right a b)))
  have eh := normalize_exponential (f:=fun n : ℕ => W ⌊δ*√(n:ℝ)⌋₊ n) (lt_min ha hb)
    (ht'.congr (fun n => by ring) (fun _ => rfl))
  let ξ := min (min a b/4) (1/40000)
  have hx : 0 < ξ := by unfold ξ; positivity
  refine ⟨ξ,hx,?_⟩
  have hr : Tendsto (fun n : ℕ => √(n:ℝ)) atTop atTop :=
    by simpa only [Real.sqrt_eq_rpow] using ((tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/2)).comp (tendsto_natCast_atTop_atTop (R:=ℝ)))
  filter_upwards [eh,W_full,hr.eventually (eventually_ge_atTop (log 2 / ξ))] with n h₃ h₄ h₅
  have h₆ : (⌊δ*√(n:ℝ)⌋₊:ℝ) ≤ δ*√(n:ℝ) := Nat.floor_le (by positivity)
  have h₇ := h₄ ⌊δ*√(n:ℝ)⌋₊ (by
    linarith only [h₆,mul_le_mul_of_nonneg_right hδ'' (sqrt_nonneg (n:ℝ))])
  refine (abs_sub_le _ _ _).trans ((add_le_add h₃ h₇).trans ?_)
  have h₈ := (div_le_iff₀' hx).mp h₅
  apply ArithmeticLaw.exp_pair_le
  · linarith only [h₈,mul_le_mul_of_nonneg_right (show ξ ≤ min a b/4 from min_le_left _ _)
      (sqrt_nonneg (n:ℝ))]
  · linarith only [h₈,mul_le_mul_of_nonneg_right (show ξ ≤ 1/40000 from min_le_right _ _)
      (sqrt_nonneg (n:ℝ))]

end
end A002956.Correction
