import Late
import DriftOpt

namespace Tilt
noncomputable section
open Real Filter
open scoped Topology

/-- At a logarithmically larger cutoff the positive remainder meets
the power scale of the unresolved coefficient. -/
theorem Law.late {x S : ℕ → ℝ} {L t : ℝ} {N : ℕ → ℕ}
    (h : Law x S L) (ht : 0 ≤ t)
    (hN : Tendsto (fun m => x (N m) / w m) atTop (𝓝 t)) :
    Tendsto (fun m => tail (mass x S m) (N m) ^ ((z m)⁻¹)) atTop
      (𝓝 (exp (1-t/(exp 1 * L)))) := by
  refine tendsto_order.mpr ⟨?_,?_⟩
  · intro r hr
    obtain ⟨a,v,ha,ht',hv,hr'⟩ := drift_lower h.hL ht hr
    have hv' := (mul_pos (exp_pos 1) h.hL).trans hv
    have hmom := drift_limit ha hv' h.hL h.pos h.rate
    filter_upwards [hmom.eventually_const_lt hr',h.raw_uncap ha hv hN ht',
      eventually_gt_atTop 1,(j_top ha).eventually h.pos,(j_top ha).eventually
        (eventually_gt_atTop 1)] with m hlt hcmp hm hp hj
    have hs := scale_pos hj
    exact hlt.trans_le (Real.rpow_le_rpow (by positivity) hcmp (inv_nonneg.mpr (z_pos hm).le))
  intro r hr
  rcases ht.eq_or_lt with h0|ht'
  · rw [← h0,zero_div,sub_zero] at hr
    filter_upwards [(root_log h.hL h.pos h.rate).eventually_lt_const hr,h.bounded,
      eventually_gt_atTop 1] with m hlt hb hm
    have hu := h.tail_le (m:=m) (N m) (B:=moment x S m) (fun n _ => le_csSup hb ⟨n,rfl⟩)
    exact (Real.rpow_le_rpow (h.tail_nn hb _) hu (inv_nonneg.mpr (z_pos hm).le)).trans_lt hlt
  obtain ⟨a,v,ha,hv,hvt,hr'⟩ := drift_upper h.hL ht' hr
  filter_upwards [(drift_limit ha hv h.hL h.pos h.rate).eventually_lt_const hr',
    (drift_ratio ha hv).eventually_lt hN hvt, (j_top ha).eventually h.bounded,
    (j_top ha).eventually (eventually_gt_atTop 1),j_gt ha,h.bounded,eventually_gt_atTop 1]
    with m hlt hcmp hb hj hgt hb' hm
  have hh := ((div_lt_div_iff_of_pos_right (w_pos hm)).mp hcmp).le
  have hhi := h.raw_cap (by omega : 0 < m) hgt.le hb (div_pos hv (scale_pos hj)) hh
  exact (Real.rpow_le_rpow (h.tail_nn hb' _) hhi (inv_nonneg.mpr (z_pos hm).le)).trans_lt hlt

end
end Tilt
