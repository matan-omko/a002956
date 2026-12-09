import Tilt

/-! Relative minimax equivalence from a strict separation of exponential scales. -/
namespace Joint
open Filter Real
open scoped Topology
noncomputable section

/-- If the normalized root of the error tends to zero and the principal
scale has positive type, then the relative error tends to zero. -/
theorem root_negligible {T B : ℕ → ℝ} {D : ℝ}
    (hD : 0 < D) (hT : ∀ᶠ m in atTop, 0 ≤ T m) (hB : ∀ᶠ m in atTop, 0 ≤ B m)
    (ht : Tendsto (fun m : ℕ => Tilt.scale m * (T m)^((m : ℝ)⁻¹)) atTop (𝓝 D))
    (hb : Tendsto (fun m : ℕ => Tilt.scale m * (B m)^((m : ℝ)⁻¹)) atTop (𝓝 0)) :
    Tendsto (fun m => B m / T m) atTop (𝓝 0) := by
  have hq : Tendsto (fun m : ℕ => (B m / T m)^((m:ℝ)⁻¹)) atTop (𝓝 0) := by
    have h := hb.div ht hD.ne'
    rw [zero_div] at h
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop 1,hT,hB] with m hm hmT hmB
    simp only [Pi.div_apply]
    rw [mul_div_mul_left _ _ (Tilt.scale_pos hm).ne',Real.div_rpow hmB hmT]
  refine squeeze_zero' ?_ ?_ hq
  · filter_upwards [hB,hT] with m h₁ h₂ using div_nonneg h₁ h₂
  · filter_upwards [hB,hT,eventually_gt_atTop 0,hq.eventually (gt_mem_nhds zero_lt_one)]
      with m h₁ h₂ hm hle
    have ha := div_nonneg h₁ h₂
    have hh := pow_le_of_le_one (Real.rpow_nonneg ha _) hle.le hm.ne'
    rwa [Real.rpow_inv_natCast_pow ha hm.ne'] at hh

theorem ratio_transfer {E T B : ℕ → ℝ} {D : ℝ}
    (hD : 0 < D) (hT : ∀ᶠ m in atTop, 0 ≤ T m)
    (he : ∀ᶠ m in atTop, |2 * E m - T m| ≤ 2 * B m)
    (ht : Tendsto (fun m : ℕ => Tilt.scale m * (T m)^((m : ℝ)⁻¹)) atTop (𝓝 D))
    (hb : Tendsto (fun m : ℕ => Tilt.scale m * (B m)^((m : ℝ)⁻¹)) atTop (𝓝 0)) :
    Tendsto (fun m => E m / T m) atTop (𝓝 (1/2)) ∧
    Tendsto (fun m : ℕ => Tilt.scale m * (E m)^((m : ℝ)⁻¹)) atTop (𝓝 D) := by
  have hB : ∀ᶠ m in atTop, 0 ≤ B m := by
    filter_upwards [he] with m hm
    linarith [abs_nonneg (2 * E m - T m)]
  have hTp : ∀ᶠ m in atTop, 0 < T m := by
    filter_upwards [hT,ht.eventually (lt_mem_nhds hD),eventually_gt_atTop 1] with m hm ha hi
    refine hm.lt_of_ne fun heq => ?_
    have hpos : 0 < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
    simp [← heq,Real.zero_rpow (inv_pos.mpr hpos).ne'] at ha
  have hr : Tendsto (fun m => E m / T m) atTop (𝓝 (1/2)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_
      (root_negligible hD hT hB ht hb)
    filter_upwards [he,hTp] with m hm hp
    rw [Real.norm_eq_abs,abs_le]
    rw [abs_le] at hm
    have heq : E m / T m - 1/2 = (E m - T m/2) / T m := by
      rw [sub_div,div_right_comm,div_self hp.ne']
    rw [heq,← neg_div,div_le_div_iff_of_pos_right hp,div_le_div_iff_of_pos_right hp]
    constructor <;> linarith
  refine ⟨hr,?_⟩
  have hroot := hr.rpow (tendsto_natCast_atTop_atTop (R := ℝ)).inv_tendsto_atTop
    (Or.inl (by norm_num : (1/2:ℝ) ≠ 0))
  have hu := ht.mul hroot
  rw [Real.rpow_zero,mul_one] at hu
  refine hu.congr' ?_
  filter_upwards [hTp,hr.eventually (lt_mem_nhds (by norm_num : (0 : ℝ) < 1/2))]
    with m hp hr'
  simp only [Pi.inv_apply]
  rw [mul_assoc,← Real.mul_rpow hp.le hr'.le,mul_div_cancel₀ _ hp.ne']

end
end Joint
