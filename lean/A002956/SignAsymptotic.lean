import A002956.Pommerening
import A002956.SecondOrder
import A002956.SignTotient
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Data.Real.Pi.Bounds

/-! The partition shift and the arithmetic cost of normalizing by n p(n). -/

namespace A002956.Sign

open Filter Topology Asymptotics Finset
open scoped Filter
noncomputable section

def lam : ℝ := Real.pi / Real.sqrt 6

def D (n : ℕ) : ℝ :=
  Real.sqrt n * ((Pommerening.ell n : ℝ) / ((n : ℝ) * partitions 1 n) - 1)

theorem lam_bounds : 1 < lam ∧ lam < 2 := by
  have h : 0 < Real.sqrt 6 := by positivity
  have h6 := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 6)
  rw [lam, lt_div_iff₀ h, div_lt_iff₀ h]
  constructor
  · nlinarith [Real.pi_gt_three]
  · nlinarith [Real.pi_lt_four]

private theorem c_half : Elementary.c / 2 = lam := by
  have h : Real.sqrt 24 = 2 * Real.sqrt 6 := by
    rw [show (24:ℝ) = 2 ^ 2 * 6 by norm_num, Real.sqrt_mul (by norm_num),
        Real.sqrt_sq (by norm_num)]
  rw [Elementary.c, h, lam, eq_div_iff (by positivity : Real.sqrt 6 ≠ 0)]
  linear_combination Real.pi / 6 * Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 6)

/-- Ratio of adjacent leading partition terms, as a smooth function of 1/√n. -/
private def step (x : ℝ) : ℝ :=
  Real.exp (Elementary.c * x / (Real.sqrt (1 + x ^ 2) + 1)) / (1 + x ^ 2)

private theorem step_deriv : HasDerivAt step lam 0 := by
  have hi := hasDerivAt_id' (0 : ℝ)
  have hu := (hi.pow 2).const_add 1
  have hv := (hu.sqrt (by norm_num)).add_const 1
  have hw := ((hi.const_mul Elementary.c).div hv (by norm_num)).exp
  have hd := hw.div hu (by norm_num)
  rw [← c_half]
  simp [show (1:ℝ)+1=2 by norm_num] at hd
  rw [show Elementary.c * 2 / 2 ^ 2 = Elementary.c / 2 by ring] at hd
  exact hd

private theorem step_limit :
    Tendsto (fun n : ℕ => Real.sqrt n * (step (1 / Real.sqrt n) - 1)) atTop (𝓝 lam) := by
  have ht : Tendsto (fun n : ℕ => 1 / Real.sqrt n) atTop (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨Power.inv_sqrt_limit, ?_⟩
    filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    change 1 / Real.sqrt n ≠ 0
    positivity
  have h0 : step 0 = 1 := by simp [step]
  simpa only [Function.comp_def, zero_add, h0, one_div, inv_inv, smul_eq_mul] using
    step_deriv.tendsto_slope_zero.comp ht

private theorem root_ratio :
    Tendsto (fun n : ℕ => Real.sqrt n / Real.sqrt (↑(n+1 : ℕ))) atTop (𝓝 1) := by
  have h1 := ((tendsto_natCast_atTop_atTop (R:=ℝ)).comp
    (tendsto_add_atTop_nat 1)).const_div_atTop 1
  have h := ((tendsto_const_nhds (x:=(1:ℝ))).sub h1).sqrt
  rw [sub_zero, Real.sqrt_one] at h
  apply h.congr'
  filter_upwards with n
  simp only [Function.comp_apply, ← Real.sqrt_div (Nat.cast_nonneg n)]
  congr 1
  push_cast
  field_simp

private def B (n : ℕ) : ℝ := scale n / Leading.main n

private theorem B_limit : Tendsto B atTop (𝓝 1) :=
  Leading.partition_limit Circle.truncation

private theorem B_change :
    Tendsto (fun n : ℕ => Real.sqrt n * (B (n+1) - B n)) atTop (𝓝 0) := by
  obtain ⟨r,hr⟩ := SecondOrder.scale_second
  have h : Tendsto (fun n : ℕ => Real.sqrt n * (B n - 1)) atTop (𝓝 r) := by
    have h0 := ((hr.trans_isLittleO (Power.next_power_small 2)).tendsto_div_nhds_zero).add_const r
    rw [zero_add] at h0
    apply h0.congr'
    filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    rw [Power.x_pow, show ((2 : ℕ):ℝ)/4 = 1/2 by norm_num, ← Real.sqrt_eq_rpow, B]
    field_simp
    ring
  have ht := (root_ratio.mul (h.comp (tendsto_add_atTop_nat 1))).sub h
  rw [one_mul, sub_self] at ht
  apply ht.congr'
  filter_upwards with n
  dsimp only [Function.comp_apply]
  rw [← mul_assoc,div_mul_cancel₀ _ (by positivity : Real.sqrt (↑(n+1 : ℕ)) ≠ 0)]
  ring

private theorem step_eq {n : ℕ} (hn : 0 < n) :
    step (1 / Real.sqrt n) =
      ((n:ℝ) / ↑(n+1 : ℕ)) * (Descent.Z (n+1) / Descent.Z n) := by
  have hn' : 0 < (n:ℝ) := by positivity
  have hu : 1 + (1 / Real.sqrt n) ^ 2 = (↑(n+1 : ℕ) : ℝ) / n := by
    rw [div_pow, Real.sq_sqrt hn'.le]
    push_cast
    field_simp
  have hδ : Elementary.c * (1 / Real.sqrt n) /
      (Real.sqrt ((↑(n+1 : ℕ) : ℝ) / n) + 1) =
      Elementary.c * Real.sqrt (↑(n+1 : ℕ)) - Elementary.c * Real.sqrt n := by
    rw [Real.sqrt_div (by positivity),div_eq_iff (by positivity)]
    field_simp
    linear_combination Elementary.c * Real.sq_sqrt hn'.le -
      Elementary.c * Real.sq_sqrt (by positivity : 0 ≤ (n:ℝ)+1)
  rw [step,hu,hδ,Real.exp_sub,Descent.Z,Descent.Z,div_div_eq_mul_div]
  ring

private theorem B_formula {n : ℕ} (hn : 0 < n) :
    B n = ((n:ℝ) / Descent.Z n * partitions 1 n) / Leading.K := by
  have ht : 0 < (n.totient:ℝ) := by exact_mod_cast Nat.totient_pos.mpr hn
  rw [B,Leading.ratio,Leading.unitScale,scale]
  congr 1
  have hz := Descent.zpos n
  field_simp
  ring

private theorem eventually_part_pos : ∀ᶠ n : ℕ in atTop, 0 < (partitions 1 n : ℝ) := by
  filter_upwards [B_limit.eventually_ne one_ne_zero] with n hn
  have h : (partitions 1 n : ℝ) ≠ 0 := by
    intro he
    apply hn
    simp [B,scale,he]
  exact lt_of_le_of_ne (Nat.cast_nonneg _) h.symm

/-- The second-order correction to p(n) cancels between adjacent arguments. -/
theorem partition_shift :
    Tendsto (fun n : ℕ => Real.sqrt n *
      ((partitions 1 (n+1) : ℝ) / partitions 1 n - 1)) atTop (𝓝 lam) := by
  have h := ((step_limit.mul (B_limit.comp (tendsto_add_atTop_nat 1))).add
    B_change).div B_limit one_ne_zero
  rw [mul_one,add_zero,div_one] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0:ℕ), eventually_part_pos] with n hn hp
  have hk : 0 < Leading.K := by unfold Leading.K; positivity
  have hz := Descent.zpos n
  have hz' := Descent.zpos (n+1)
  dsimp only [Function.comp_apply,Pi.div_apply]
  rw [step_eq hn, B_formula hn, B_formula (Nat.succ_pos n)]
  field_simp
  ring

private theorem series_three {n : ℕ} (h : Nat.Coprime n 6) :
    Deep.series 3 partitionPart n = (n.totient:ℝ) * partitions 1 (n+1) := by
  have h2 : ¬ 2 ∣ n := fun e => by
    have := Nat.dvd_gcd e (by decide : 2 ∣ 6)
    rw [h.gcd_eq_one] at this
    norm_num at this
  have h3 : ¬ 3 ∣ n := fun e => by
    have := Nat.dvd_gcd e (by decide : 3 ∣ 6)
    rw [h.gcd_eq_one] at this
    norm_num at this
  have hc0 : Deep.coeff 1 0 = 1 := by
    rw [Deep.coeff_nine (by decide) (by decide)]
    norm_num [moments]
  have hc1 : Deep.coeff 1 1 = 1 := by
    rw [Deep.coeff_nine (by decide) (by decide)]
    norm_num [moments]
  rw [Deep.series, show Icc 1 3 = ({1,2,3} : Finset ℕ) by decide]
  norm_num [Deep.row,Deep.weight,h2,h3,sum_range_succ,hc0,hc1,delta,partitionPart]

private theorem shift_error :
    Tendsto (fun n : ℕ => Real.sqrt n *
      ((actual n - Deep.series 3 partitionPart n) / scale n)) atTop (𝓝 0) := by
  have h := ((Power.normalized_series 2).trans_isLittleO
    (Power.next_power_small 2)).tendsto_div_nhds_zero
  have ht := h.div B_limit one_ne_zero
  rw [zero_div] at ht
  apply ht.congr'
  filter_upwards [B_limit.eventually_ne one_ne_zero] with n hn
  have hm : Leading.main n ≠ 0 := fun he => hn (by simp [B,he])
  simp only [Pi.div_apply]
  rw [Power.x_pow,show ((2 : ℕ):ℝ)/4 = 1/2 by norm_num, ← Real.sqrt_eq_rpow,
      Power.normalized, B, ← sub_div]
  rw [div_right_comm, div_div_div_cancel_right₀ hm, one_div, div_inv_eq_mul, mul_comm]

private theorem scale_shift :
    Tendsto (fun n : ℕ => Real.sqrt n * (actual n / scale n - 1))
      (atTop ⊓ 𝓟 {n : ℕ | Nat.Coprime n 6}) (𝓝 lam) := by
  have h := (shift_error.add partition_shift).mono_left
    (inf_le_left (b := 𝓟 {n : ℕ | Nat.Coprime n 6}))
  rw [zero_add] at h
  apply h.congr'
  apply eventually_inf_principal.mpr
  filter_upwards [eventually_gt_atTop (0:ℕ), eventually_part_pos] with n hn hp hc
  have ht : 0 < (n.totient:ℝ) := by exact_mod_cast Nat.totient_pos.mpr hn
  rw [series_three hc,scale]
  field_simp
  ring

/-- On orders prime to six, the only second-order contribution is the shift
of the ordinary partition function. The subtraction accounts for all nonunits. -/
theorem D_asymptotic :
    Tendsto (fun n : ℕ => D n - ((n.totient : ℝ) / n * lam -
      ((n : ℝ) - n.totient) / Real.sqrt n))
      (atTop ⊓ 𝓟 {n : ℕ | Nat.Coprime n 6}) (𝓝 0) := by
  have ht := (scale_shift.sub_const lam).abs
  simp only [sub_self, abs_zero] at ht
  have hb := ht.add (Power.inv_sqrt_limit.mono_left inf_le_left)
  rw [zero_add] at hb
  rw [tendsto_zero_iff_abs_tendsto_zero]
  refine squeeze_zero' (.of_forall (fun _ => abs_nonneg _)) ?_ hb
  apply eventually_inf_principal.mpr
  filter_upwards [eventually_gt_atTop (0:ℕ), eventually_part_pos] with n hn hp _
  have ht' : 0 < (n.totient:ℝ) := by exact_mod_cast Nat.totient_pos.mpr hn
  have hn' : 0 < (n:ℝ) := by positivity
  have hφ : (n.totient:ℝ) / n ≤ 1 := by
    rw [div_le_iff₀ hn',one_mul]
    exact_mod_cast Nat.totient_le n
  have hp' : (1:ℝ) ≤ partitions 1 n := by
    exact_mod_cast (show 1 ≤ partitions 1 n from Nat.cast_pos.mp hp)
  have he : D n - ((n.totient : ℝ) / n * lam - ((n:ℝ) - n.totient) / Real.sqrt n) =
      (n.totient : ℝ) / n * (Real.sqrt n * (actual n / scale n - 1) - lam) -
      (1 / Real.sqrt n) / partitions 1 n := by
    have hgap : ((n:ℝ) - n.totient) / Real.sqrt n =
        Real.sqrt n * (1 - (n.totient:ℝ) / n) := by
      rw [div_eq_iff (by positivity), mul_right_comm, ← sq, Real.sq_sqrt hn'.le]
      field_simp
    have hinv : 1 / Real.sqrt n = Real.sqrt n / n := by
      rw [div_eq_div_iff (by positivity) hn'.ne', ← sq, Real.sq_sqrt hn'.le, one_mul]
    have hmain : (n.totient:ℝ) / n * (actual n / scale n) =
        (a n:ℝ) / (n * (partitions 1 n:ℝ)) := by
      rw [scale,actual]
      field_simp
      ring
    rw [D, Pommerening.ell_cast hn, hgap, hinv, sub_div, ←hmain]
    ring
  rw [Function.comp_apply, he]
  apply (abs_sub _ _).trans
  apply add_le_add
  · rw [abs_mul, abs_of_pos (div_pos ht' hn')]
    exact mul_le_of_le_one_left (abs_nonneg _) hφ
  · rw [abs_of_nonneg (by positivity)]
    exact div_le_self (by positivity) hp'

/-- A factor of two or three makes the totient loss macroscopic. -/
theorem D_bad : Tendsto D (atTop ⊓ 𝓟 {n : ℕ | ¬ Nat.Coprime n 6}) atBot := by
  have hs : Tendsto (fun n : ℕ => Real.sqrt n) atTop atTop := by
    simpa only [Function.comp_def,Real.sqrt_eq_rpow] using
      (tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/2)).comp
        (tendsto_natCast_atTop_atTop (R:=ℝ))
  apply tendsto_atBot.mpr
  intro b
  apply eventually_inf_principal.mpr
  filter_upwards [eventually_gt_atTop (0:ℕ), eventually_part_pos,
    hs.eventually (eventually_ge_atTop (-6 * b)),
    leading_equivalents.2.1.eventually (eventually_lt_nhds (by norm_num : (1:ℝ) < 5/4))]
    with n hn hp hb ha hc
  have ht : 0 < (n.totient:ℝ) := by exact_mod_cast Nat.totient_pos.mpr hn
  have hφ : 3 * (n.totient:ℝ) ≤ 2 * (n:ℝ) := by exact_mod_cast bad_totient hc
  have ham := (div_lt_iff₀ (show 0 < scale n by unfold scale; positivity)).mp ha
  have hle : (Pommerening.ell n:ℝ) ≤ actual n := by
    unfold actual
    exact_mod_cast Pommerening.ell_le n
  have hratio : (Pommerening.ell n:ℝ) / ((n:ℝ) * partitions 1 n) ≤ 5/6 := by
    rw [div_le_iff₀ (by positivity)]
    unfold scale at ham
    linarith [mul_le_mul_of_nonneg_right hφ hp.le]
  unfold D
  nlinarith [mul_le_mul_of_nonneg_left hratio (Real.sqrt_nonneg n)]

end
end A002956.Sign
