import GevreyCore
import TiltDefs
import Unconditional

/-! # The actual count has a positive moment model

The fixed correction from Paper I yields a nonnegative sequence whose supremal moments
are asymptotic to the full supremum, including its multiplicative constant.
All coefficient oscillations and negative excursions are negligible on
this scale. -/
namespace A002956.Joint
noncomputable section
open Real Filter ArithmeticLaw PolarEnvelope
open scoped Topology

abbrev H (m : ℕ) : ℝ := maxError scaledResidual m

private theorem H_nonneg : ∀ᶠ m in atTop, 0 ≤ H m := by
  filter_upwards [sharp_uniform_type.1] with m hm
  have hl : 0 ≤ scaledResidual m 1 := by unfold scaledResidual X; positivity
  exact hl.trans (le_csSup hm (Set.mem_range_self 1))

theorem H_pos : ∀ᶠ m in atTop, 0 < H m :=
  positive_of_type (w := PolarEnvelope.scale) (by positivity : 0 < 1 / (exp 1 * √(48*(π/√6))))
    H_nonneg sharp_uniform_type.2

theorem power_small_of_lt {u : ℕ → ℝ} (hu : ∀ᶠ m in atTop, 0 ≤ u m) {a : ℝ}
    (ha : a < 1 / (exp 1 * √(48*(π/√6)))) (ht : ∀ᶠ m in atTop, PolarEnvelope.scale m * u m ≤ a) :
    Tendsto (fun m => u m ^ m / H m) atTop (𝓝 0) :=
  dominated_power (w := PolarEnvelope.scale) (by positivity : 0 < 1 / (exp 1 * √(48*(π/√6))))
    ((eventually_gt_atTop 1).mono fun _ hm => scale_pos hm)
    H_nonneg sharp_uniform_type.2 hu ha ht

theorem power_small {u : ℕ → ℝ} (hu : ∀ᶠ m in atTop, 0 ≤ u m)
    (ht : Tendsto (fun m => PolarEnvelope.scale m * u m) atTop (𝓝 0)) :
    Tendsto (fun m => u m ^ m / H m) atTop (𝓝 0) := by
  obtain ⟨a,ha,ha'⟩ := exists_between (by positivity : 0 < 1 / (exp 1 * √(48*(π/√6))))
  exact power_small_of_lt hu ha' ((ht.eventually_lt_const ha).mono fun _ h => h.le)

theorem gevrey_small {C : ℝ} (hc : 0 ≤ C) :
    Tendsto (fun m : ℕ => (C * √(m:ℝ))^m / H m) atTop (𝓝 0) :=
  power_small (u := fun m => C * √(m:ℝ)) (Eventually.of_forall fun _ => by positivity)
    (scale_small C)

theorem root_transfer {α : Type*} {l : Filter α} {s : α → ℕ} {E : α → ℝ}
    (hs : Tendsto s l atTop) (he : Tendsto (fun i => E i / H (s i)) l (𝓝 (1/2))) :
    Tendsto (fun i => PolarEnvelope.scale (s i) * E i ^ ((s i:ℝ)⁻¹)) l
      (𝓝 (1 / (exp 1 * √(48*(π/√6))))) :=
  equivalent_type (w := fun i => PolarEnvelope.scale (s i)) (M := fun i => H (s i))
    hs (hs.eventually H_pos) (sharp_uniform_type.2.comp hs) (by norm_num : 0 < (1/2:ℝ)) he

private theorem coeff_half (m : ℕ) (hm : 0 < m) (n : ℕ) :
    |Power.C Minimax.A002956Result.rows m n| ≤ (coefD * √(m:ℝ))^m := by
  have h : (m.factorial:ℝ) ≤ (m:ℝ)^m := by exact_mod_cast Nat.factorial_le_pow m
  have ht := Real.sqrt_le_sqrt h
  rw [Real.sqrt_eq_rpow ((m:ℝ)^m), ← Real.rpow_natCast_mul (by positivity),
      mul_comm (m:ℝ), Real.rpow_mul_natCast (by positivity), ← Real.sqrt_eq_rpow] at ht
  have hcoeff : |Power.C Minimax.A002956Result.rows m n| ≤ coefD^m * √(m.factorial:ℝ) :=
    Power.Gevrey.upper Minimax.A002956Result.local_rows hm n
  rw [mul_pow]
  exact hcoeff.trans (mul_le_mul_of_nonneg_left ht (by unfold coefD; positivity))

private theorem scaled_split {a : ℕ → ℕ → ℝ} {C : ℝ} (h : Corrected residual a C)
    (m : ℕ) (hm : 0 < m) (n : ℕ) :
    |X n ^ m * residual m n - X n ^ m * secondary a n| ≤ (C * √(m:ℝ))^m := by
  have hx : 0 ≤ X n ^ m := by unfold X; positivity
  rw [← mul_sub, abs_mul, abs_of_nonneg hx]
  have hc := h.nonneg
  by_cases hn : n = 0
  · rw [hn,X,Nat.cast_zero,sqrt_zero,sqrt_zero,zero_pow hm.ne',zero_mul]
    positivity
  have hn' := Nat.pos_of_ne_zero hn
  have he : X n * (C * √((m:ℝ) / R n)) = C * √(m:ℝ) := by
    rw [X,R,sqrt_div (by positivity)]
    have : 0 < √(√(n:ℝ)) := by positivity
    field_simp
  exact (mul_le_mul_of_nonneg_left (h.error m n hm hn') hx).trans_eq (by rw [← mul_pow,he])

theorem moment_bounds :
    ∃ (S : ℕ → ℝ) (C : ℝ), 0 < C ∧ (∀ n, 0 ≤ S n) ∧ (∀ n, S n ≤ C) ∧
      ∀ m : ℕ, 0 < m → ∀ n : ℕ,
      |Power.C Minimax.A002956Result.rows m n| ≤ (C * √(m:ℝ))^m ∧
      |X n ^ m * residual m n - X n ^ m * S n| ≤ (C * √(m:ℝ))^m := by
  obtain ⟨δ,_,C,_,_,_,_,hc⟩ := corrected_expansion
  obtain ⟨K,hk,hs⟩ := hc.rows.bounded
  refine clipped_expansion (Y:=X) (Z:=fun m n => X n ^ m * residual m n)
    (c:=Power.C Minimax.A002956Result.rows)
    (fun n => by unfold X; positivity) hc.nonneg (by unfold coefD; positivity : 0 ≤ coefD)
    hk hs ?_ coeff_half (scaled_split hc)
  obtain ⟨_,_,_,_,_,_,_,_,_,_,e⟩ := hc.rows
  filter_upwards [e] with n hn
  exact Finset.sum_nonneg fun g hg => (hn g hg).1

theorem endpoint_bounds :
    ∃ C : ℝ, 0 < C ∧ ∀ m : ℕ, 0 < m → ∀ n : ℕ,
      |Power.C Minimax.A002956Result.rows m n| ≤ (C * √(m:ℝ))^m ∧
      -(C * √(m:ℝ))^m ≤ X n ^ m * residual m n ∧
      X n ^ m * residual m n ≤ (C * √(m:ℝ))^m + (C * X n)^m := by
  obtain ⟨S,C,hc,hs,hsc,h⟩ := moment_bounds
  let B := max C 1
  have hb : C ≤ B := le_max_left _ _
  have hb' : 1 ≤ B := le_max_right _ _
  refine ⟨B,hc.trans_le hb,fun m hm n => ?_⟩
  obtain ⟨hcoef,hz⟩ := h m hm n
  have hh := pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right hb
    (sqrt_nonneg (m:ℝ))) m
  have hx : 0 ≤ X n ^ m := by unfold X; positivity
  have hsn : 0 ≤ X n ^ m * S n := mul_nonneg hx (hs n)
  have hsu : X n ^ m * S n ≤ (B * X n)^m := by
    rw [mul_comm B,mul_pow]
    exact mul_le_mul_of_nonneg_left ((hsc n).trans (hb.trans (le_self_pow₀ hb' hm.ne'))) hx
  exact ⟨hcoef.trans hh,by linarith only [hsn,(abs_le.mp hz).1,hh],
    by linarith only [hsu,(abs_le.mp hz).2,hh]⟩

theorem moment_type {S : ℕ → ℝ} {C : ℝ} (hc : 0 < C) (hs : ∀ n, 0 ≤ S n)
    (hz : ∀ m : ℕ, 0 < m → ∀ n,
      |X n ^ m * residual m n - X n ^ m * S n| ≤ (C * √(m:ℝ))^m) :
    (∀ᶠ m : ℕ in atTop, BddAbove (Set.range (fun n => X n ^ m * S n))) ∧
    Tendsto (fun m => Tilt.moment X S m / H m) atTop (𝓝 1) ∧
    Tendsto (fun m => PolarEnvelope.scale m * Tilt.moment X S m ^ ((m:ℝ)⁻¹)) atTop
      (𝓝 (1 / (exp 1 * √(48*(π/√6))))) := by
  have hdev : ∀ᶠ m : ℕ in atTop, ∀ n : ℕ,
      |scaledResidual m n - X n ^ m * S n| ≤ (C * √(m:ℝ))^m := by
    filter_upwards [eventually_gt_atTop 0] with m hm
    intro n
    have hx : 0 ≤ X n ^ m := by unfold X; positivity
    have h := (abs_abs_sub_abs_le_abs_sub (X n ^ m * residual m n) (X n ^ m * S n)).trans
      (hz m hm n)
    rw [abs_of_nonneg (mul_nonneg hx (hs n)),abs_mul,abs_of_nonneg hx] at h
    exact h
  obtain ⟨hb,he⟩ := sup_equivalent (u := scaledResidual) (v := fun m n => X n ^ m * S n)
    sharp_uniform_type.1 H_pos hdev (gevrey_small hc.le)
  exact ⟨hb,he,equivalent_type (s := id) (w := PolarEnvelope.scale) (M := H) (E := Tilt.moment X S)
    tendsto_id H_pos sharp_uniform_type.2 zero_lt_one he⟩

end
end A002956.Joint
