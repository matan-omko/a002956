import Drift

/-! Optimizing the logarithmic tail bound and recovering its zero endpoint. -/
namespace Tilt
open Real Filter Set
open scoped Topology
noncomputable section

private theorem at_drift {L : ℝ} (hL : 0 < L) (a : ℝ) :
    exp 1 * (L / (exp 1 * L)) ^ a = exp (1 - a) := by
  rw [Real.rpow_def_of_pos (by positivity), ← exp_add, log_div hL.ne' (by positivity),
    log_mul (exp_pos 1).ne' hL.ne', log_exp]
  congr 1
  ring

private theorem drift_cont {L a : ℝ} (hL : 0 < L) :
    ContinuousAt (fun v => exp 1 * (L / v)^a) (exp 1 * L) :=
  continuousAt_const.mul ((continuousAt_const.div continuousAt_id
    (show exp 1 * L ≠ 0 by positivity)).rpow_const (Or.inl (by
      change L / (exp 1 * L) ≠ 0
      positivity)))

theorem drift_lower {L t r : ℝ} (hL : 0 < L) (ht : 0 ≤ t)
    (hr : r < exp (1-t/(exp 1*L))) :
    ∃ a v : ℝ, 0 < a ∧ t < exp 1 * L * a ∧ exp 1 * L < v ∧ r < exp 1 * (L/v)^a := by
  have hc : ContinuousAt (fun x : ℝ => exp (1-x)) (t/(exp 1*L)) := by fun_prop
  have hi : ∀ᶠ a in 𝓝[>] (t/(exp 1*L)), r < exp (1-a) :=
    (tendsto_nhdsWithin_of_tendsto_nhds hc).eventually (lt_mem_nhds hr)
  obtain ⟨a,ha,har⟩ := (eventually_mem_nhdsWithin.and hi).exists
  rw [← at_drift hL a] at har
  have hv : ∀ᶠ v in 𝓝[>] (exp 1*L), r < exp 1 * (L/v)^a :=
    (tendsto_nhdsWithin_of_tendsto_nhds (drift_cont (a:=a) hL)).eventually (lt_mem_nhds har)
  obtain ⟨v,hv,hvr⟩ := (eventually_mem_nhdsWithin.and hv).exists
  have he := mul_pos (exp_pos 1) hL
  exact ⟨a,v,lt_of_le_of_lt (div_nonneg ht he.le) ha, (div_lt_iff₀' he).mp ha, hv, hvr⟩

theorem drift_upper {L t r : ℝ} (hL : 0 < L) (ht : 0 < t)
    (hr : exp (1-t/(exp 1*L)) < r) :
    ∃ a v : ℝ, 0 < a ∧ 0 < v ∧ v*a < t ∧ exp 1 * (L/v)^a < r := by
  have he := mul_pos (exp_pos 1) hL
  let a := t/(exp 1*L)
  have ha : 0 < a := div_pos ht he
  have har : exp 1 * (L / (exp 1 * L)) ^ a < r := (at_drift hL a).trans_lt hr
  have hv : ∀ᶠ v in 𝓝[<] (exp 1*L), exp 1 * (L/v)^a < r :=
    (tendsto_nhdsWithin_of_tendsto_nhds (drift_cont (a:=a) hL)).eventually (gt_mem_nhds har)
  have hp : ∀ᶠ v in 𝓝[<] (exp 1*L), 0 < v := mem_nhdsWithin_of_mem_nhds (lt_mem_nhds he)
  obtain ⟨v,hv,hpv,hvr⟩ := (eventually_mem_nhdsWithin.and (hp.and hv)).exists
  have hvt := mul_lt_mul_of_pos_right (mem_Iio.mp hv) ha
  rw [show exp 1 * L * a = t from mul_div_cancel₀ _ he.ne'] at hvt
  exact ⟨a,v,ha,hpv,hvt,hvr⟩

theorem root_log {L : ℝ} {M : ℕ → ℝ} (hL : 0 < L)
    (hM : ∀ᶠ m in atTop, 0 < M m)
    (h : Tendsto (fun m : ℕ => scale m * M m ^ ((m:ℝ)⁻¹)) atTop (𝓝 L)) :
    Tendsto (fun m => M m ^ ((z m)⁻¹)) atTop (𝓝 (exp 1)) := by
  have htop : Tendsto (fun m : ℕ => log (m:ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hlog : Tendsto (fun m : ℕ => log (log (m:ℝ)) / log (m:ℝ)) atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp htop
  have hr := (((h.log hL.ne').div_atTop htop).sub (hlog.div_const 2)).add
    (tendsto_const_nhds (x := (1 : ℝ)))
  rw [zero_div, sub_zero, zero_add] at hr
  refine (Real.continuous_exp.continuousAt.tendsto.comp hr).congr' ?_
  filter_upwards [eventually_gt_atTop 1, hM] with m hm hM'
  have hp : 1 < (m:ℝ) := by exact_mod_cast hm
  have hl := log_pos hp
  have hp' := zero_lt_one.trans hp
  dsimp only [Function.comp_apply, Pi.sub_apply, Pi.add_apply]
  rw [rpow_def_of_pos hM' ((z m)⁻¹), log_mul (scale_pos hm).ne' (by positivity), log_rpow hM',
    scale, log_div (sqrt_pos.2 hl).ne' hp'.ne', log_sqrt hl.le, z]
  congr 1
  field_simp
  ring

end
end Tilt
