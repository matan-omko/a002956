import Mathlib

/-!
# Competition of two scales

At any diverging logarithmic scale, a positive floor fixes the type until the
moment overtakes it. Above that threshold one recovers the factor one half.
-/
namespace Joint
open Filter Real
open scoped Topology
noncomputable section

variable {ι : Type*} {l : Filter ι} {E T B L w : ι → ℝ} {D a : ℝ}

/-- A strict gap between two root limits gives relative equivalence. -/
theorem separated_ratio (hw : Tendsto w l atTop) (ha : 0 < a) (had : a < D)
    (hB : ∀ᶠ m in l, 0 ≤ B m) (hT : ∀ᶠ m in l, 0 ≤ T m)
    (he : ∀ᶠ m in l, |2 * E m - T m| ≤ 2 * B m)
    (ht : Tendsto (fun m => (T m)^((w m)⁻¹)) l (𝓝 D))
    (hb : Tendsto (fun m => (B m)^((w m)⁻¹)) l (𝓝 a)) :
    Tendsto (fun m => E m / T m) l (𝓝 (1/2)) := by
  have hD := ha.trans had
  have hw' := hw.eventually (eventually_gt_atTop 0)
  have hTp : ∀ᶠ m in l, 0 < T m := by
    filter_upwards [hT,ht.eventually (lt_mem_nhds hD),hw'] with m hm ht' hp
    exact hm.lt_of_ne (fun heq => by simp [← heq,zero_rpow (inv_pos.mpr hp).ne'] at ht')
  have hq : Tendsto (fun m => (B m / T m)^((w m)⁻¹)) l (𝓝 (a/D)) := by
    refine (hb.div ht hD.ne').congr' ?_
    filter_upwards [hB,hT] with m h₁ h₂
    exact (div_rpow h₁ h₂ _).symm
  obtain ⟨u,hu,hu'⟩ := exists_between ((div_lt_one hD).mpr had)
  have hy := (tendsto_rpow_atTop_of_base_lt_one u
    (lt_trans (by norm_num : (-1:ℝ) < 0) ((div_pos ha hD).trans hu)) hu').comp hw
  have hrel : Tendsto (fun m => B m / T m) l (𝓝 0) := by
    refine squeeze_zero' ?_ ?_ hy
    · filter_upwards [hB,hT] with m h₁ h₂ using div_nonneg h₁ h₂
    · filter_upwards [hB,hT,hw',hq.eventually (gt_mem_nhds hu)] with m h₁ h₂ hp h
      have hc := div_nonneg h₁ h₂
      have h' := Real.rpow_le_rpow (Real.rpow_nonneg hc _) h.le hp.le
      rwa [Real.rpow_inv_rpow hc hp.ne'] at h'
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hrel
  filter_upwards [he,hTp] with m hm hp
  have heq : E m / T m - 1/2 = (E m - T m/2) / T m := by
    rw [sub_div,div_right_comm,div_self hp.ne']
  rw [Real.norm_eq_abs,abs_le,heq,← neg_div,div_le_div_iff_of_pos_right hp,
    div_le_div_iff_of_pos_right hp]
  rw [abs_le] at hm
  constructor <;> linarith

/-- The maximum law covers equality of types as well as strict separation. -/
theorem max_transfer (hw : Tendsto w l atTop) (ha : 0 < a)
    (hB : ∀ᶠ m in l, 0 ≤ B m) (hT : ∀ᶠ m in l, 0 ≤ T m)
    (hL : ∀ᶠ m in l, 0 ≤ L m)
    (he : ∀ᶠ m in l, |2 * E m - T m| ≤ 2 * B m)
    (hlo : ∀ᶠ m in l, L m ≤ E m)
    (ht : Tendsto (fun m => (T m)^((w m)⁻¹)) l (𝓝 D))
    (hb : Tendsto (fun m => (B m)^((w m)⁻¹)) l (𝓝 a))
    (hl : Tendsto (fun m => (L m)^((w m)⁻¹)) l (𝓝 a)) :
    Tendsto (fun m => (E m)^((w m)⁻¹)) l (𝓝 (max a D)) ∧
    (a < D → Tendsto (fun m => E m / T m) l (𝓝 (1/2))) := by
  have hrat := fun h => separated_ratio hw ha h hB hT he ht hb
  refine ⟨?_,hrat⟩
  have hw' := hw.eventually (eventually_gt_atTop 0)
  rcases lt_or_ge a D with hd|hd
  · have hD := ha.trans hd
    have hr := hrat hd
    have hroot := hr.rpow hw.inv_tendsto_atTop (Or.inl (by norm_num : (1/2:ℝ) ≠ 0))
    have ht' := ht.mul hroot
    rw [Real.rpow_zero,mul_one] at ht'
    rw [max_eq_right hd.le]
    refine ht'.congr' ?_
    filter_upwards [hT,ht.eventually (lt_mem_nhds hD),hw',
      hr.eventually (lt_mem_nhds (by norm_num : (0 : ℝ) < 1/2))] with m hm hpos hp hr'
    have htpos := hm.lt_of_ne (fun heq => by
      simp [← heq,Real.zero_rpow (inv_pos.mpr hp).ne'] at hpos)
    simp only [Pi.inv_apply]
    rw [← Real.mul_rpow hm hr'.le,mul_div_cancel₀ _ htpos.ne']
  · have h2 : Tendsto (fun m => (2:ℝ)^((w m)⁻¹)) l (𝓝 1) := by
      simpa only [Real.rpow_zero] using
        (tendsto_const_nhds (x := (2:ℝ)) (f := l)).rpow hw.inv_tendsto_atTop
          (Or.inl (by norm_num : (2:ℝ) ≠ 0))
    have hmax := h2.mul (hb.max ht)
    rw [one_mul,max_eq_left hd] at hmax
    rw [max_eq_left hd]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hl hmax ?_ ?_
    · filter_upwards [hL,hlo,hw'] with m hm he' hp using
        Real.rpow_le_rpow hm he' (inv_pos.mpr hp).le
    · filter_upwards [hT,hB,he,hL,hlo,hw'] with m hm hb' he' hl' hlo' hp
      have hr := (inv_pos.mpr hp).le
      have hem := hl'.trans hlo'
      have h := (abs_le.mp he').2
      rcases le_total (T m) (B m) with hle|hle
      · have htop : E m ≤ 2 * B m := by linarith
        have hu := Real.rpow_le_rpow hem htop hr
        rw [Real.mul_rpow (by norm_num) hb',← max_eq_left (Real.rpow_le_rpow hm hle hr)] at hu
        exact hu
      · have htop : E m ≤ 2 * T m := by linarith
        have hu := Real.rpow_le_rpow hem htop hr
        rw [Real.mul_rpow (by norm_num) hm,← max_eq_right (Real.rpow_le_rpow hb' hle hr)] at hu
        exact hu

theorem gevrey_log_root {c : ℝ} (hc : 0 < c) :
    Tendsto (fun m : ℕ => ((c * √(m:ℝ))^m)^(((m:ℝ) * log (m:ℝ))⁻¹))
      atTop (𝓝 (exp (1/2))) := by
  have hg := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have h := (Real.continuous_exp.tendsto _).comp ((hg.const_div_atTop (log c)).add (tendsto_const_nhds (x := (1/2:ℝ))))
  rw [zero_add] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 1] with m hm
  have hp : 1 < (m:ℝ) := by exact_mod_cast hm
  have hn : 0 < (m:ℝ) := zero_lt_one.trans hp
  have hlog := Real.log_pos hp
  simp only [Function.comp_apply]
  rw [Real.rpow_def_of_pos (by positivity),Real.log_pow,Real.log_mul hc.ne'
    (Real.sqrt_pos.mpr hn).ne',Real.log_sqrt hn.le]
  congr 1
  field_simp
  ring

end
end Joint
