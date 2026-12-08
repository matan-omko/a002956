import A002956.Leading

namespace A002956.Leading
open Filter Topology Elementary Descent
noncomputable section

theorem partition_limit (tr : Elementary.Truncation) :
    Tendsto (fun n => scale n / Leading.main n) atTop (𝓝 1) := by
  have hk : K ≠ 0 := by unfold K; positivity
  have he : Tendsto (fun n : ℕ => (n:ℝ)/Z n * elementaryPart 1 n) atTop (𝓝 K) := by
    simpa [colorOrder,amplitude_one] using shift_limit (by decide : 0<1) 0
  obtain ⟨l,_,hl,_,ho⟩ := ordinary tr
  have hp : ∀ᶠ n : ℕ in atTop, 0 < partitionPart 1 n := by
    filter_upwards [ho] with n hn
    exact pos_of_mul_pos_left ((mul_pos hl (zpos n)).trans_le hn.1) (Nat.cast_nonneg _)
  obtain ⟨C,_,hc⟩ := tr 1 (by decide)
  have hr : Tendsto (fun n : ℕ => elementaryPart 1 n / partitionPart 1 n) atTop (𝓝 1) := by
    have ht := ((tendsto_rpow_atTop (show 0 < omittedOrder 1 by unfold omittedOrder; positivity)).comp
      (tendsto_natCast_atTop_atTop (R:=ℝ))).const_div_atTop C
    rw [tendsto_iff_norm_sub_tendsto_zero]
    apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) _ ht
    filter_upwards [hc,hp] with n hn hpn
    rw [Real.norm_eq_abs,div_sub_one hpn.ne',abs_div,abs_of_pos hpn,abs_sub_comm,div_le_iff₀ hpn]
    exact hn.trans_eq (by simp only [Function.comp_apply]; ring)
  have ha := (he.div hr one_ne_zero).div_const K
  rw [div_one,div_self hk] at ha
  apply ha.congr'
  filter_upwards [hr.eventually_ne one_ne_zero,eventually_gt_atTop (0:ℕ)] with n hn hnp
  have ht : (0:ℝ)<n.totient := by exact_mod_cast Nat.totient_pos.mpr hnp
  have hel : elementaryPart 1 n ≠ 0 := fun h => hn (by rw [h,zero_div])
  rw [ratio scale,Pi.div_apply,div_div_eq_mul_div]
  change _ = (n:ℝ)/(↑n.totient*Z n) * (↑n.totient*partitionPart 1 n) / K
  rw [show (n:ℝ)/(↑n.totient*Z n) * (↑n.totient*partitionPart 1 n) =
        (n:ℝ)/Z n * partitionPart 1 n by
      rw [← mul_assoc,mul_comm (↑n.totient:ℝ) (Z n),← div_div,div_mul_cancel₀ _ ht.ne'],
    mul_right_comm ((n:ℝ)/Z n) _ _,mul_div_cancel_right₀ _ hel]

end
end A002956.Leading
