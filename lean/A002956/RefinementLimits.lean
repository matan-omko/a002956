import A002956.SecondOrder
import A002956.BandsArithmetic
import A002956.PowerOptimal

namespace A002956.SecondOrder
open Filter Topology Asymptotics Leading.Principal
noncomputable section

/-- Exact global endpoints of any sequence tracking the arithmetic correction. -/
theorem extrema_of_bands {f : ℕ → ℝ}
    (hf : Tendsto (fun n => f n - oscillation n) atTop (𝓝 0)) :
    liminf f atTop = 0 ∧ limsup f atTop = (32/3:ℝ)^(1/4:ℝ) := by
  let c := (32/3:ℝ)^(1/4:ℝ)
  have upper (y : ℝ) (hy : c < y) : ∀ᶠ n in atTop, f n < y := by
    filter_upwards [hf.eventually (gt_mem_nhds (sub_pos.mpr hy))] with n hn
    have hh : oscillation n ≤ c := oscillation_le n
    linarith
  have lower (y : ℝ) (hy : y < 0) : ∀ᶠ n in atTop, y < f n := by
    filter_upwards [hf.eventually (lt_mem_nhds hy)] with n hn
    exact hn.trans_le (sub_le_self _ (oscillation_nonneg n))
  have hu : IsBoundedUnder (· ≤ ·) atTop f :=
    ⟨c+1,(upper (c+1) (by linarith)).mono (fun _ h => h.le)⟩
  have hl : IsBoundedUnder (· ≥ ·) atTop f :=
    ⟨-1,(lower (-1) (by norm_num)).mono (fun _ h => h.le)⟩
  constructor
  · apply le_antisymm _ ((le_liminf_iff hu.isCoboundedUnder_ge hl).mpr lower)
    apply liminf_le_of_le hl
    intro a ha
    have ht : Tendsto (fun k : ℕ => 2*k+1) atTop atTop :=
      tendsto_atTop_mono (fun n => by dsimp; omega) tendsto_id
    exact ge_of_tendsto (band_odd hf) (ht.eventually ha)
  · apply le_antisymm ((limsup_le_iff hl.isCoboundedUnder_le hu).mpr upper)
    apply le_limsup_of_le hu
    intro a ha
    have ht : Tendsto (fun k : ℕ => 4*k+2) atTop atTop :=
      tendsto_atTop_mono (fun n => by dsimp; omega) tendsto_id
    exact le_of_tendsto (band_two hf) (ht.eventually ha)

/-- Changing from signed error relative to the main term to absolute
error relative to the count preserves the quarter-power oscillation. -/
theorem relative_of_bands {f : ℕ → ℝ}
    (hp : Tendsto (fun n => actual n / f n) atTop (𝓝 1))
    (hf : Tendsto (fun n => w n * (actual n / f n - 1) - oscillation n) atTop (𝓝 0)) :
    Tendsto (fun n => w n * relError f n - oscillation n) atTop (𝓝 0) := by
  have ha : Tendsto (fun n => |w n * (actual n / f n - 1)| - oscillation n) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_abs_tendsto_zero]
    refine squeeze_zero (fun _ => abs_nonneg _) (fun n => ?_) (by simpa using hf.abs)
    simpa only [abs_of_nonneg (oscillation_nonneg n)] using
      abs_abs_sub_abs_le_abs_sub (w n * (actual n / f n - 1)) (oscillation n)
  have hb : Tendsto (fun n => oscillation n * (actual n / f n - 1)) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_abs_tendsto_zero]
    have hh := ((hp.sub_const 1).abs).const_mul ((32/3:ℝ)^(1/4:ℝ))
    rw [sub_self,abs_zero,mul_zero] at hh
    refine squeeze_zero (fun _ => abs_nonneg _) (fun n => ?_) hh
    rw [Function.comp_apply,abs_mul,abs_of_nonneg (oscillation_nonneg n)]
    exact mul_le_mul_of_nonneg_right (oscillation_le n) (abs_nonneg _)
  have h := (ha.sub hb).div hp one_ne_zero
  rw [sub_zero,zero_div] at h
  apply h.congr'
  filter_upwards [hp.eventually (lt_mem_nhds zero_lt_one),eventually_gt_atTop (0:ℕ)] with n hu hn
  have hn' : 0 < actual n := by unfold actual; exact_mod_cast a_pos hn
  have hfp : 0 < f n := by
    by_contra! hnp
    exact (not_le_of_gt hu) (div_nonpos_of_nonneg_of_nonpos hn'.le hnp)
  simp only [Pi.div_apply]
  rw [abs_mul,abs_of_pos (w_pos hn),div_sub_one hfp.ne',abs_div,abs_of_pos hfp,relError]
  field_simp
  ring

/-- No polynomial saving over the exponent 1/4 is possible. -/
theorem sharp_of_bands {e : ℕ → ℝ}
    (he : Tendsto (fun n => w n * e n - oscillation n) atTop (𝓝 0))
    {α : ℝ} (hα : 1/4 < α) :
    ¬ e =O[atTop] (fun n : ℕ => 1 / (n:ℝ)^α) := by
  intro h
  have hs := h.trans_isLittleO (Power.faster (L:=1) (α:=α) (by simpa using hα))
  have hz : Tendsto (fun n => w n * e n) atTop (𝓝 0) := by
    apply hs.tendsto_div_nhds_zero.congr'
    filter_upwards with n
    rw [Nat.cast_one,one_div,div_inv_eq_mul,mul_comm,w]
  have ht : Tendsto (fun k : ℕ => 4*k+2) atTop atTop :=
    tendsto_atTop_mono (fun n => by dsimp; omega) tendsto_id
  have hn : (32/3:ℝ)^(1/4:ℝ) ≠ 0 := by positivity
  exact hn (tendsto_nhds_unique (band_two he) (hz.comp ht))

end
end A002956.SecondOrder
