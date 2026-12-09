import Mathlib

/-! Scaling of moments under a proportional change of order. -/
namespace Tilt
open Real Filter
open scoped Topology
noncomputable section

def scale (m : ℕ) : ℝ := √(log (m : ℝ)) / m

def k (a : ℝ) (m : ℕ) : ℕ := ⌊a * m⌋₊

theorem scale_pos {m : ℕ} (hm : 1 < m) : 0 < scale m :=
  div_pos (Real.sqrt_pos.2 (log_pos (by exact_mod_cast hm)))
    (by exact_mod_cast (show 0 < m by omega))

theorem k_top {a : ℝ} (ha : 0 < a) : Tendsto (k a) atTop atTop :=
  tendsto_nat_floor_atTop.comp (tendsto_natCast_atTop_atTop.const_mul_atTop ha)

theorem k_ratio {a : ℝ} (ha : 0 < a) :
    Tendsto (fun m : ℕ => (k a m : ℝ) / m) atTop (𝓝 a) :=
  (tendsto_nat_floor_mul_div_atTop ha.le).comp tendsto_natCast_atTop_atTop

theorem log_ratio {a : ℝ} (ha : 0 < a) :
    Tendsto (fun m : ℕ => log (k a m : ℝ) / log (m : ℝ)) atTop (𝓝 1) := by
  have h := ((k_ratio ha).log ha.ne').div_atTop
    (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ)))
  have h' := h.add (tendsto_const_nhds (x := (1 : ℝ)))
  rw [zero_add] at h'
  refine h'.congr' ?_
  filter_upwards [eventually_gt_atTop 1, (k_top ha).eventually (eventually_gt_atTop 0)]
    with m hm hk
  have hn : 1 < (m:ℝ) := by exact_mod_cast hm
  have hp : 0 < (k a m : ℝ) := by exact_mod_cast hk
  change log ((k a m : ℝ) / m) / log (m : ℝ) + 1 = _
  rw [log_div hp.ne' (by linarith)]
  field_simp [(log_pos hn).ne']

theorem scale_ratio {a : ℝ} (ha : 0 < a) :
    Tendsto (fun m : ℕ => scale m / scale (k a m)) atTop (𝓝 a) := by
  have h := (k_ratio ha).div (log_ratio ha).sqrt (by simp)
  rw [Real.sqrt_one, div_one] at h
  refine h.congr' ?_
  filter_upwards [(k_top ha).eventually (eventually_gt_atTop 1)] with m hk
  have hp : 0 < log (k a m : ℝ) := log_pos (by exact_mod_cast hk)
  dsimp [scale]
  rw [Real.sqrt_div hp.le]
  simp only [div_eq_mul_inv, mul_inv_rev, inv_inv]
  ring

theorem tilted {A : ℕ → ℝ} {L a : ℝ} (ha : 0 < a) (hL : 0 < L)
    (hA : ∀ᶠ m in atTop, 0 < A m)
    (h : Tendsto (fun m : ℕ => scale m * (A m)^((m:ℝ)⁻¹)) atTop (𝓝 L)) :
    Tendsto (fun m : ℕ => (A (k a m))^((m:ℝ)⁻¹) * (scale m)^((k a m:ℝ)/m))
      atTop (𝓝 ((a * L) ^ a)) := by
  have hu := ((scale_ratio ha).mul (h.comp (k_top ha))).rpow
    (k_ratio ha) (Or.inl (mul_pos ha hL).ne')
  refine hu.congr' ?_
  filter_upwards [eventually_gt_atTop 1, (k_top ha).eventually (eventually_gt_atTop 1),
    (k_top ha).eventually hA] with m hm hk hpos
  have hp : 0 < (k a m : ℝ) := by exact_mod_cast (show 0 < k a m by omega)
  dsimp only [Function.comp_apply]
  rw [← mul_assoc, div_mul_cancel₀ _ (scale_pos hk).ne',
    Real.mul_rpow (scale_pos hm).le (Real.rpow_nonneg hpos.le _),
    ← Real.rpow_mul hpos.le, ← mul_div_assoc, inv_mul_cancel₀ hp.ne', one_div, mul_comm]

theorem tilt_power {a x : ℝ} (ha : 0 < a) (hx : 0 < x) :
    Tendsto (fun m : ℕ => x ^ (1 - (k a m : ℝ) / m)) atTop (𝓝 (x ^ (1-a))) :=
  tendsto_const_nhds.rpow (tendsto_const_nhds.sub (k_ratio ha)) (Or.inl hx.ne')

def profile (L a : ℝ) := (a * L) ^ a

/-- At its optimizing radius, the tilted power of any different order
lies strictly below the moment profile. The strict logarithm inequality
avoids taking derivatives or choosing an unspecified perturbation. -/
theorem profile_gap {L a b : ℝ} (hL : 0 < L) (ha : 0 < a) (hb : 0 < b) (hne : b ≠ a) :
    profile L b * (exp 1 * b * L) ^ (a - b) < profile L a := by
  have h := mul_lt_mul_of_pos_left
    (log_lt_sub_one_of_pos (div_pos hb ha) (div_ne_one_of_ne hne)) ha
  rw [log_div hb.ne' ha.ne', mul_sub a (b/a), mul_div_cancel₀ b ha.ne'] at h
  unfold profile
  apply (log_lt_log_iff (by positivity) (by positivity)).mp
  rw [log_mul (by positivity) (by positivity), log_rpow (by positivity),
    log_rpow (by positivity), log_rpow (by positivity), log_mul hb.ne' hL.ne',
    log_mul (by positivity) hL.ne', log_mul (exp_pos 1).ne' hb.ne', log_exp, log_mul ha.ne' hL.ne']
  linarith

theorem left_gap {L a u : ℝ} (hL : 0 < L) (ha : 0 < a) (hu : 0 < u)
    (hu' : u < exp 1 * a * L) :
    ∃ b : ℝ, 0 < b ∧ b < a ∧ profile L b * u ^ (a-b) < profile L a := by
  let b := u / (exp 1 * L)
  have hb : 0 < b := by unfold b; positivity
  have hba : b < a := (div_lt_iff₀ (by positivity : 0 < exp 1 * L)).mpr (by
    convert hu' using 1; ring)
  have he : exp 1 * b * L = u := by unfold b; field_simp; ring
  exact ⟨b, hb, hba, by simpa only [he] using profile_gap hL ha hb hba.ne⟩

theorem right_gap {L a v : ℝ} (hL : 0 < L) (ha : 0 < a)
    (hv : exp 1 * a * L < v) :
    ∃ b : ℝ, a < b ∧ profile L b * v ^ (a-b) < profile L a := by
  let b := v / (exp 1 * L)
  have hba : a < b := (lt_div_iff₀ (by positivity : 0 < exp 1 * L)).mpr (by
    convert hv using 1; ring)
  have he : exp 1 * b * L = v := by unfold b; field_simp; ring
  exact ⟨b, hba, by simpa only [he] using profile_gap hL ha (ha.trans hba) hba.ne'⟩

end
end Tilt
