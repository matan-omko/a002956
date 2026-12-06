import A002956.PowerSharp
import A002956.DeepTheorem
import A002956.LeadingResult
import A002956.PowerMain

namespace A002956.Power
open Filter Topology Asymptotics
noncomputable section

/-- The absolute relative error and the signed error after dividing
by the leading asymptotic have the same little-o scale. -/
theorem relative_small {f : ℕ → ℝ} {L : ℕ}
    (h : relError f =o[atTop] (fun n : ℕ => 1/(n:ℝ)^((L:ℝ)/4))) :
    Tendsto (fun n => (normalized n - f n / Leading.main n) / x n ^ L)
      atTop (𝓝 0) := by
  have ht := h.tendsto_div_nhds_zero.mul (leading_of_truncation Circle.truncation)
  rw [zero_mul] at ht
  rw [tendsto_zero_iff_abs_tendsto_zero]
  apply ht.congr'
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  have ha : 0 < actual n := Nat.cast_pos.mpr (a_pos hn)
  have hp : 0 < (n:ℝ)^((L:ℝ)/4) := by positivity
  have ht : 0 < (n.totient:ℝ) := by exact_mod_cast Nat.totient_pos.mpr hn
  have hm : 0 < Leading.main n := by unfold Leading.main; positivity
  have hx := x_pow n L
  simp only [Function.comp_apply]
  rw [normalized,← sub_div,hx,abs_div,abs_div,abs_of_pos hm,
    abs_of_pos (by positivity : 0 < 1 / (n:ℝ)^((L:ℝ)/4)),relError]
  field_simp

theorem relative_little {f : ℕ → ℝ} {L : ℕ}
    (h : relError f =o[atTop] (fun n : ℕ => 1/(n:ℝ)^((L:ℝ)/4))) :
    (fun n => normalized n - f n / Leading.main n) =o[atTop] (fun n => x n ^ L) := by
  refine isLittleO_of_tendsto' ?_ (relative_small h)
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  have hp : 0 < x n ^ L := by unfold x; positivity
  exact fun h => (hp.ne' h).elim

theorem faster {L : ℕ} {α : ℝ} (ha : (L:ℝ)/4 < α) :
    (fun n : ℕ => 1/(n:ℝ)^α) =o[atTop] (fun n : ℕ => 1/(n:ℝ)^((L:ℝ)/4)) := by
  apply isLittleO_of_tendsto'
  · filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    have hp : 0 < 1/(n:ℝ)^((L:ℝ)/4) := by positivity
    exact fun h => (hp.ne' h).elim
  have ht := ((tendsto_rpow_atTop (sub_pos.mpr ha)).comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))).const_div_atTop 1
  apply ht.congr'
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  have hp : 0 < (n:ℝ) := by exact_mod_cast hn
  simp only [Function.comp_apply,Real.rpow_sub hp,one_div,inv_div,inv_div_inv]

end
end A002956.Power

namespace A002956.Power
open Filter Asymptotics
noncomputable section

/-- At every cutoff both divisor formulas have the optimal relative exponent. -/
theorem optimal (K : ℕ) (P : ℕ → ℕ → ℝ) (hp : P=partitionPart ∨ P=Deep.elementary (K+1)) :
    ¬ relError (Deep.series (K+1) P) =o[atTop] (fun n : ℕ => 1/(n:ℝ)^(((K:ℝ)+1)/4)) := by
  intro he
  obtain ⟨a,ha⟩ := exists_local
  obtain ⟨b,hb,ht⟩ := probe K P hp
  have hh := relative_little (L:=K+1) (f:=Deep.series (K+1) P) (by push_cast; exact he)
  have hs := (hh.add (ht.trans_isLittleO (next_power_small (K+1)))).congr
    (fun n => sub_add_sub_cancel _ _ _) (fun _ => rfl)
  exact ha.top_exclusion (K+1) b hb
    (ha.good.unique_through (K+1) hs (periodic_family a) (periodic_family b))

theorem optimal_faster (K : ℕ) (P : ℕ → ℕ → ℝ) (hp : P=partitionPart ∨ P=Deep.elementary (K+1))
    {α : ℝ} (ha : ((K:ℝ)+1)/4 < α) :
    ¬ relError (Deep.series (K+1) P) =O[atTop] (fun n : ℕ => 1/(n:ℝ)^α) := by
  intro h
  apply optimal K P hp
  have ht := faster (L:=K+1) (α:=α) (by push_cast; exact ha)
  push_cast at ht
  exact h.trans_isLittleO ht

end
end A002956.Power
