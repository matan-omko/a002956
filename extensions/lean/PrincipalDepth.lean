import PrincipalNormalization
import Aggregate
import ArithmeticFamilies

/-! From a uniform error for each frozen principal row to exponential
accuracy of the original quarter-power series at proportional depth. -/
namespace A002956.Correction
noncomputable section
open Finset Real Filter ArithmeticLaw

theorem principal_of_row {U : ℝ} {a : ℕ → ℕ → ℝ} (hu : 0 ≤ U)
    (h : ∀ {m g q : ℕ}, 0 < g → g ≤ m → g ≤ q → 2*(1/√(q:ℝ)) ≤ Power.Gevrey.radius g m →
      |frozenRow mainTerm m g q - ∑ i ∈ range ((m-g)/2+1), a g i * (1/√(q:ℝ))^i| ≤
        2 * (|Elementary.lead g| * U^m) * ((1/√(q:ℝ))/Power.Gevrey.radius g m)^((m-g)/2+1)) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ : ℝ, 0<δ → δ ≤ δ₀ →
      ∃ ξ : ℝ, 0 < ξ ∧ ∀ᶠ n : ℕ in atTop,
        |principal ⌊δ*√(n:ℝ)⌋₊ n -
          Power.trunc (Power.C a) (⌊δ*√(n:ℝ)⌋₊-1) n| ≤ exp (-ξ*√(n:ℝ)) := by
  let C := 6144*U
  have hc : 0 ≤ C := by unfold C; positivity
  refine ⟨1/(32+4*C^2),by positivity,fun δ hd hδ => ?_⟩
  have hl := (le_div_iff₀ (by positivity : 0 < 32+4*C^2)).mp hδ
  have he := floor_depth (C:=C) hd (by linarith)
  have hp := he.positive
  obtain ⟨b,hb,he⟩ := he
  refine ⟨log 2*b,mul_pos (log_pos (by norm_num)) hb,?_⟩
  filter_upwards [he,hp,eventually_gt_atTop 0] with n hn hm hn'
  let m := ⌊δ*R n⌋₊
  have hr : 0 < R n := by unfold R; positivity
  have hx : Power.x n ^ 2 * R n = 1 := by
    rw [Power.x_pow,show ((2:ℕ):ℝ)/4 = 1/2 by norm_num,←sqrt_eq_rpow]
    exact one_div_mul_cancel hr.ne'
  have hs : 32*(m:ℝ) ≤ R n := by
    have h32 : 32*δ ≤ 1 := by linarith [mul_nonneg hd.le (sq_nonneg C)]
    have hml : (m:ℝ) ≤ δ*R n := Nat.floor_le (by positivity)
    linarith [mul_le_mul_of_nonneg_right h32 hr.le]
  change |principal m n - Power.trunc (Power.C a) (m-1) n| ≤ exp (-(log 2*b)*R n)
  rw [principal_frozen hm hs]
  apply (Power.Gevrey.aggregate (a:=a) hm hs hu (P:=frozenRow mainTerm m)
    (fun _ _ hg hgm hgq hq => h hg hgm hgq hq)).trans
  exact power_at_depth' hr (by unfold Power.x; positivity) hx hc hn.1 hn.2

end
end A002956.Correction
