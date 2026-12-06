import A002956.ColorBridge
import A002956.Leading

namespace A002956.Sharp
open Filter Topology Finset Elementary Descent Leading
noncomputable section

/-- The g=1 relative truncation bound is O(n^(-5/2)).
Every fixed shift therefore disappears at the n^(9/4) scale. -/
theorem first_shift (s : ℕ) :
    Tendsto (fun n : ℕ => (n:ℝ)^(9/4:ℝ) * (n / Z n) *
      (partitionPart 1 (n+s) - elementaryPart 1 (n+s))) atTop (𝓝 0) := by
  have hg : 1∈rows := by decide
  obtain ⟨C,hC,htr⟩ := Circle.truncation 1 hg
  have hq := close Circle.truncation hg
  have he : Tendsto (fun n : ℕ => (n:ℝ)/Z n * elementaryPart 1 (n+s)) atTop (𝓝 K) := by
    simpa [colorOrder,amplitude_one] using shift_limit (by decide : 0<1) s
  have hd := (tendsto_rpow_atTop (show (0:ℝ)<1/4 by norm_num)).comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))
  have ht := (he.const_mul (C*2)).div_atTop hd
  rw [tendsto_zero_iff_abs_tendsto_zero]
  apply squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _) _ ht
  filter_upwards [(tendsto_add_atTop_nat s).eventually htr,
    (tendsto_add_atTop_nat s).eventually hq,eventually_gt_atTop (0:ℕ)] with n hn hb hp
  have np : (0:ℝ)<n := by exact_mod_cast hp
  have zp := zpos n
  have pn : 0≤partitionPart 1 (n+s) := Nat.cast_nonneg _
  have hc : (n:ℝ)^omittedOrder 1 ≤ ((n+s:ℕ):ℝ)^omittedOrder 1 :=
    Real.rpow_le_rpow np.le (by exact_mod_cast Nat.le_add_right n s)
      (by unfold omittedOrder; positivity)
  have hm := (hn.trans (div_le_div_of_nonneg_left (mul_nonneg hC pn)
    (Real.rpow_pos_of_pos np _) hc)).trans
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hb.1 hC) (by positivity))
  have hex : (n:ℝ)^omittedOrder 1 = (n:ℝ)^(9/4:ℝ)*(n:ℝ)^(1/4:ℝ) := by
    rw [←Real.rpow_add np]
    norm_num [omittedOrder,degree]
  rw [hex] at hm
  simp only [Function.comp_apply]
  rw [abs_mul,abs_of_pos (show 0<(n:ℝ)^(9/4:ℝ)*(n/Z n) by positivity)]
  apply (mul_le_mul_of_nonneg_left hm (by positivity : 0≤(n:ℝ)^(9/4:ℝ)*(n/Z n))).trans_eq
  have hne := (Real.rpow_pos_of_pos np (9/4:ℝ)).ne'
  rw [← div_div,mul_comm ((n:ℝ)^(9/4:ℝ)),mul_assoc,← mul_div_assoc,
      mul_div_cancel₀ _ hne]
  ring

theorem first_difference (j s : ℕ) :
    Tendsto (fun n : ℕ => (n:ℝ)^(9/4:ℝ) * (n / Z n) *
      (delta (partitionPart 1) j (n+s) - delta (elementaryPart 1) j (n+s))) atTop (𝓝 0) := by
  induction j generalizing s with
  | zero => exact first_shift s
  | succ j ih =>
    have h := (ih (s+1)).sub (ih s)
    rw [sub_zero] at h
    apply h.congr'
    filter_upwards with n
    simp only [delta,Nat.add_assoc]
    ring

theorem first :
    Tendsto (fun n : ℕ => (n:ℝ)^(9/4:ℝ) *
      ((formulaRow partitionPart 1 n - formulaRow elementaryPart 1 n) / Leading.main n))
      atTop (𝓝 0) := by
  have h := (tendsto_finset_sum (range (degree 1+1)) (fun j _ =>
    (first_difference j 0).const_mul (coeff 1 j))).div_const K
  simp only [Nat.add_zero,mul_zero,sum_const_zero,zero_div] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  have ht : (0:ℝ)<n.totient := by exact_mod_cast Nat.totient_pos.mpr hn
  rw [ratio (fun n => formulaRow partitionPart 1 n - formulaRow elementaryPart 1 n)]
  simp only [formulaRow,if_pos (one_dvd _),Nat.div_one,unitScale,coeff]
  rw [← mul_sub,← mul_assoc ((n:ℝ)/_),mul_comm (↑n.totient:ℝ) (Z n),
    ← div_div,div_mul_cancel₀ _ ht.ne',← sum_sub_distrib,mul_sum]
  rw [← mul_div_assoc _ _ K, mul_sum]
  congr 1
  exact sum_congr rfl fun _ _ => by ring

end
end A002956.Sharp
