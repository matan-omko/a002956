import Tilt

/-! Logarithmic changes of moment order. -/
namespace Tilt
open Real Filter
open scoped Topology
noncomputable section

def z (m : ℕ) : ℝ := m * log (m:ℝ)
def w (m : ℕ) : ℝ := m * √(log (m:ℝ))
def j (a : ℝ) (m : ℕ) : ℕ := ⌊a * m * log (m:ℝ)⌋₊

theorem z_top : Tendsto z atTop atTop :=
  tendsto_natCast_atTop_atTop.atTop_mul_atTop₀
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)

theorem z_pos {m : ℕ} (hm : 1 < m) : 0 < z m :=
  mul_pos (by exact_mod_cast (show 0 < m by omega)) (log_pos (by exact_mod_cast hm))

theorem w_pos {m : ℕ} (hm : 1 < m) : 0 < w m :=
  mul_pos (by exact_mod_cast (show 0 < m by omega)) (sqrt_pos.2 (log_pos (by exact_mod_cast hm)))

theorem j_top {a : ℝ} (ha : 0 < a) : Tendsto (j a) atTop atTop := by
  unfold j
  simpa [Function.comp_def, z, mul_assoc] using
    (tendsto_nat_floor_atTop.comp (z_top.const_mul_atTop ha))

theorem j_ratio {a : ℝ} (ha : 0 < a) :
    Tendsto (fun m => (j a m : ℝ) / z m) atTop (𝓝 a) := by
  simpa [Function.comp_def, j, z, mul_assoc] using
    ((tendsto_nat_floor_mul_div_atTop ha.le).comp z_top)

private theorem log_top : Tendsto (fun m : ℕ => log (m:ℝ)) atTop atTop :=
  Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

private theorem loglog :
    Tendsto (fun m : ℕ => log (log (m:ℝ)) / log (m:ℝ)) atTop (𝓝 0) :=
  Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp log_top

theorem j_log_ratio {a : ℝ} (ha : 0 < a) :
    Tendsto (fun m => log (j a m : ℝ) / log (m:ℝ)) atTop (𝓝 1) := by
  have h := ((((j_ratio ha).log ha.ne').div_atTop log_top).add loglog).add
    (tendsto_const_nhds (x := (1 : ℝ)))
  rw [zero_add, zero_add] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 1,(j_top ha).eventually (eventually_gt_atTop 1)]
    with m hm hj
  have hm' : 1 < (m:ℝ) := by exact_mod_cast hm
  have hj' : 1 < (j a m:ℝ) := by exact_mod_cast hj
  have hl := log_pos hm'
  rw [log_div (by linarith) (z_pos hm).ne', z, log_mul (by linarith) hl.ne']
  field_simp
  ring

theorem j_scale {a : ℝ} (ha : 0 < a) :
    Tendsto (fun m => scale (j a m) * w m) atTop (𝓝 (1/a)) := by
  have h := (j_log_ratio ha).sqrt.div (j_ratio ha) ha.ne'
  rw [sqrt_one] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 1,(j_top ha).eventually (eventually_gt_atTop 1)]
    with m hm hj
  have hl : 0 < log (m:ℝ) := log_pos (by exact_mod_cast hm)
  have hl' : 0 < log (j a m:ℝ) := log_pos (by exact_mod_cast hj)
  have hp : 0 < (m:ℝ) := by exact_mod_cast (show 0 < m by omega)
  have hp' : 0 < (j a m:ℝ) := by exact_mod_cast (show 0 < j a m by omega)
  dsimp only [Pi.div_apply,scale,z,w]
  rw [Real.sqrt_div hl'.le]
  field_simp
  ring_nf
  rw [Real.sq_sqrt hl.le]
  ring

theorem drift_ratio {a v : ℝ} (ha : 0 < a) (_hv : 0 < v) :
    Tendsto (fun m => (v / scale (j a m)) / w m) atTop (𝓝 (v*a)) := by
  have ht := (tendsto_const_nhds (x:=v)).div (j_scale ha) (by positivity)
  rw [one_div, div_inv_eq_mul] at ht
  exact ht.congr' (Eventually.of_forall fun m => div_mul_eq_div_div v _ _)

theorem drift_base {a v : ℝ} (ha : 0 < a) (hv : 0 < v) :
    Tendsto (fun m => (v / scale (j a m)) ^ (log (m:ℝ))⁻¹) atTop (𝓝 (exp 1)) := by
  have ht := ((((drift_ratio ha hv).log (mul_pos hv ha).ne').div_atTop log_top).add
    (loglog.div_const 2)).add (tendsto_const_nhds (x := (1 : ℝ)))
  rw [zero_div, zero_add, zero_add] at ht
  refine (Real.continuous_exp.continuousAt.tendsto.comp ht).congr' ?_
  filter_upwards [eventually_gt_atTop 1,(j_top ha).eventually (eventually_gt_atTop 1)]
    with m hm hj
  have hp : 1 < (m:ℝ) := by exact_mod_cast hm
  have hl := log_pos hp
  have hb := div_pos hv (scale_pos hj)
  dsimp only [Function.comp_apply]
  rw [rpow_def_of_pos hb, log_div hb.ne' (w_pos hm).ne', w,
    log_mul (by linarith) (sqrt_pos.2 hl).ne', log_sqrt hl.le]
  congr 1
  field_simp
  ring

private theorem drift_identity {m i : ℕ} {u A v : ℝ} (hm : 1 < m) (hi : 1 < i)
    (hu : 0 < u) (hA : 0 < A) (hv : 0 < v) :
    (v/u) ^ (log (m:ℝ))⁻¹ * ((u * A^((i:ℝ)⁻¹))/v)^((i:ℝ) / z m)
    = (((v/u)^((m:ℝ) - (i:ℝ))) * A)^((z m)⁻¹) := by
  have hm' : 0 < (m:ℝ) := by exact_mod_cast (show 0 < m by omega)
  have hi' : 0 < (i:ℝ) := by exact_mod_cast (show 0 < i by omega)
  have he : (u * A^((i:ℝ)⁻¹))/v = A^((i:ℝ)⁻¹)/(v/u) := by field_simp; ring
  have hmz : (m:ℝ) * (z m)⁻¹ = (log (m:ℝ))⁻¹ := by
    rw [z, mul_inv_rev, mul_left_comm, mul_inv_cancel₀ hm'.ne', mul_one]
  rw [he, div_rpow (Real.rpow_nonneg hA.le _) (div_pos hv hu).le, ← rpow_mul hA.le,
    ← mul_div_assoc ((i:ℝ)⁻¹) (i:ℝ) (z m),inv_mul_cancel₀ hi'.ne',one_div,
    Real.mul_rpow (by positivity) hA.le, ← rpow_mul (div_pos hv hu).le,
    sub_mul, hmz, rpow_sub (div_pos hv hu), div_eq_mul_inv (i:ℝ) (z m)]
  ring

theorem drift_limit {M : ℕ → ℝ} {L a v : ℝ} (ha : 0 < a) (hv : 0 < v) (hL : 0 < L)
    (hM : ∀ᶠ m in atTop, 0 < M m)
    (h : Tendsto (fun m => scale m * M m ^ ((m:ℝ)⁻¹)) atTop (𝓝 L)) :
    Tendsto (fun m : ℕ =>
      (((v / scale (j a m)) ^ ((m:ℝ)-(j a m:ℝ))) * M (j a m)) ^ ((z m)⁻¹))
        atTop (𝓝 (exp 1 * (L/v)^a)) := by
  have hr := ((h.comp (j_top ha)).div_const v).rpow (j_ratio ha) (Or.inl (div_pos hL hv).ne')
  refine ((drift_base ha hv).mul hr).congr' ?_
  filter_upwards [eventually_gt_atTop 1, (j_top ha).eventually (eventually_gt_atTop 1),
    (j_top ha).eventually hM] with m hm hi hp
  exact drift_identity hm hi (scale_pos hi) hp hv

theorem j_gt {a : ℝ} (ha : 0 < a) : ∀ᶠ m in atTop, m < j a m := by
  have ht := (j_ratio ha).pos_mul_atTop ha log_top
  filter_upwards [eventually_gt_atTop 1, ht.eventually (eventually_gt_atTop 1)] with m hm h
  have hp : 1 < (m:ℝ) := by exact_mod_cast hm
  have hm' : 0 < (m:ℝ) := zero_lt_one.trans hp
  change 1 < (j a m:ℝ) / z m * log (m:ℝ) at h
  rw [z, div_mul_eq_div_div, div_mul_cancel₀ _ (log_pos hp).ne', one_lt_div hm'] at h
  exact_mod_cast h

end
end Tilt
