import Moving
import Drift

/-! The limiting tail profiles at the unbounded endpoint. -/
namespace Tilt
noncomputable section
open Filter Real
open scoped Topology

variable {x S : ℕ → ℝ} {L : ℝ} {N : ℕ → ℕ}

theorem Law.tail_nonnegative (h : Law x S L) (m n : ℕ) : 0 ≤ tail (mass x S m) n := by
  apply Real.sSup_nonneg
  rintro _ ⟨j,_,rfl⟩
  exact h.nn m j

theorem Law.escape (h : Law x S L)
    (hN : Tendsto (fun m => scale m * x (N m)) atTop atTop) :
    Tendsto (fun m => scale m * tail (mass x S m) (N m) ^ ((m:ℝ)⁻¹)) atTop (𝓝 0) := by
  have ht := (h.peaks (by norm_num : (0:ℝ) < 2)).div_atTop hN
  refine squeeze_zero' ?_ ?_ ht
  · filter_upwards [eventually_gt_atTop 1] with m hm
    exact mul_nonneg (scale_pos hm).le (Real.rpow_nonneg (h.tail_nonnegative m _) _)
  filter_upwards [eventually_gt_atTop 1,hN.eventually (eventually_gt_atTop 0),
    (k_top (by norm_num : (0:ℝ) < 2)).eventually h.bounded] with m hm hv hb
  have hk : k 2 m = 2 * m := by
    unfold k
    rw [show 2 * (m:ℝ) = ((2*m:ℕ):ℝ) by push_cast; rfl,Nat.floor_natCast]
  have he : 1 - (k 2 m:ℝ) / m = -(1:ℝ) := by
    have hp : 0 < (m:ℝ) := by exact_mod_cast (show 0 < m by omega)
    rw [hk]
    push_cast
    field_simp
    ring
  have hc := h.cap (N:=N m) hm (show m ≤ k 2 m by rw [hk]; omega) hb hv le_rfl
  rw [he, Real.rpow_neg_one, ← div_eq_mul_inv] at hc
  exact hc

theorem Law.escape_log (h : Law x S L)
    (hN : Tendsto (fun m => x (N m) / w m) atTop atTop) :
    Tendsto (fun m => tail (mass x S m) (N m) ^ ((z m)⁻¹)) atTop (𝓝 0) := by
  refine tendsto_order.mpr ⟨fun a ha => Eventually.of_forall fun m =>
    ha.trans_le (Real.rpow_nonneg (h.tail_nonnegative m _) _),?_⟩
  intro b hb
  let v := exp 1 * L / b + 1
  have hL := h.hL
  have hv : 0 < v := by unfold v; positivity
  have hlt : exp 1 * (L/v)^(1:ℝ) < b := by
    rw [Real.rpow_one, ← mul_div_assoc, div_lt_iff₀ hv]
    have hu := (div_lt_iff₀ hb).mp (show exp 1 * L / b < v from lt_add_one _)
    rwa [mul_comm b]
  have hu := (drift_limit one_pos hv h.hL h.pos h.rate).eventually_lt_const hlt
  have hbase := (drift_ratio one_pos hv).eventually_lt_const (lt_add_one (v*1))
  have ht : Tendsto (fun m : ℕ => log (m:ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hu,hbase,hN.eventually (eventually_ge_atTop (v*1+1)),eventually_gt_atTop 1,
      (j_top one_pos).eventually (eventually_gt_atTop 1), (j_top one_pos).eventually h.bounded,
      ht.eventually (eventually_ge_atTop 1)] with m h₁ h₂ h₃ hm hi hbnd hlog
  have hi' : m ≤ j 1 m := by
    apply Nat.le_floor
    rw [one_mul]
    exact le_mul_of_one_le_right (by positivity) hlog
  have hn : v / scale (j 1 m) ≤ x (N m) :=
    (div_le_div_iff_of_pos_right (w_pos hm)).mp (h₂.le.trans h₃)
  have hc := h.raw_cap (N:=N m) (show 0 < m by omega) hi' hbnd
    (div_pos hv (scale_pos hi)) hn
  exact (Real.rpow_le_rpow (h.tail_nonnegative m _) hc (inv_nonneg.mpr (z_pos hm).le)).trans_lt h₁

end
end Tilt
