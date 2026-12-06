import A002956.FirstOrder

namespace A002956.Deep
open Asymptotics Filter Topology
noncomputable section

private theorem lower : scale =O[atTop] actual := by
  apply isBigO_iff.mpr
  refine ⟨2,?_⟩
  filter_upwards [(FirstOrder.partition_ratio Circle.truncation).eventually
    (lt_mem_nhds (show (1:ℝ)/2 < 1 by norm_num))] with n h
  have hs : 0≤scale n := by unfold scale; positivity
  have ha : 0≤actual n := by unfold actual; positivity
  rw [Real.norm_of_nonneg hs,Real.norm_of_nonneg ha]
  change 1/2 < actual n / scale n at h
  rcases hs.eq_or_lt with he | hp
  · rw [← he]; positivity
  · linarith [(lt_div_iff₀ hp).mp h]

theorem relative {f : ℕ → ℝ} {L : ℕ}
    (h : (fun n => actual n - f n) =O[atTop] err L) :
    relError f =O[atTop] (fun n : ℕ => 1 / (n:ℝ)^((L:ℝ)/4)) := by
  have h' := h.trans (lower.mul (isBigO_refl (fun n : ℕ => 1 / (n:ℝ)^((L:ℝ)/4)) atTop))
  obtain ⟨C,hC,hb⟩ := isBigO_iff'.mp h'
  refine isBigO_iff.mpr ⟨C,?_⟩
  filter_upwards [hb,eventually_gt_atTop (0:ℕ)] with n hh hn
  have ha : 0 < actual n := Nat.cast_pos.mpr (a_pos hn)
  rw [Real.norm_of_nonneg (by unfold relError; positivity),relError,div_le_iff₀ ha]
  rw [norm_mul, Real.norm_of_nonneg ha.le,Real.norm_eq_abs (actual n - f n)] at hh
  exact hh.trans_eq (by ring)

/-- The all-orders theorem in the K convention of the paper. -/
theorem all_orders (K : ℕ) :
    (relError (series (K+1) partitionPart) =O[atTop]
      (fun n : ℕ => 1 / (n:ℝ)^(((K:ℝ)+1)/4))) ∧
    (relError (series (K+1) (elementary (K+1))) =O[atTop]
      (fun n : ℕ => 1 / (n:ℝ)^(((K:ℝ)+1)/4))) := by
  obtain ⟨h₁,h₂⟩ := expansion (K+1) (Nat.succ_pos _)
  simpa only [Nat.cast_add,Nat.cast_one] using And.intro (relative h₁) (relative h₂)

end
end A002956.Deep
