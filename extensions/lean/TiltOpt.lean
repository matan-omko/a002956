import Tilt

/-! The normalized tail profile and its optimizing radius. -/
namespace Tilt
open Real Filter Set
open scoped Topology
noncomputable section

def curve (L t : ℝ) := if t ≤ exp 1 * L then L else t * exp (-t / (exp 1 * L))

theorem curve_pos {L t : ℝ} (hL : 0 < L) : 0 < curve L t := by
  unfold curve
  split
  · exact hL
  · next h => exact mul_pos ((mul_pos (exp_pos _) hL).trans (lt_of_not_ge h)) (exp_pos _)

/-- Evaluation at the unique optimizing radius. -/
theorem at_radius {L a : ℝ} (hL : 0 < L) (ha : 0 < a) :
    profile L a * (exp 1 * a * L) ^ (1-a) = exp 1 * a * L * exp (-a) := by
  unfold profile
  apply log_injOn_pos (mem_Ioi.mpr (by positivity)) (mem_Ioi.mpr (by positivity))
  rw [log_mul (by positivity) (by positivity), log_rpow (by positivity),
    log_rpow (by positivity), log_mul (by positivity) (exp_pos _).ne',
    log_mul (mul_pos (exp_pos 1) ha).ne' hL.ne', log_mul (exp_pos 1).ne' ha.ne',
    log_mul ha.ne' hL.ne', log_exp, log_exp]
  ring

theorem curve_eq {L t : ℝ} (hL : 0 < L) (ht : exp 1 * L < t) :
    curve L t = profile L (t/(exp 1*L)) * t^(1-t/(exp 1*L)) := by
  have ht' := (mul_pos (exp_pos 1) hL).trans ht
  have h := at_radius hL (div_pos ht' (mul_pos (exp_pos 1) hL))
  have he : exp 1 * (t / (exp 1 * L)) * L = t := by field_simp; ring
  rw [he] at h
  rw [curve, if_neg (not_le_of_gt ht), neg_div, h]

private theorem above {f : ℝ → ℝ} {x r : ℝ} (hc : ContinuousAt f x) (h : r < f x) :
    ∃ y, x < y ∧ r < f y := by
  have h' : ∀ᶠ y in 𝓝[>] x, r < f y :=
    (tendsto_nhdsWithin_of_tendsto_nhds hc).eventually (lt_mem_nhds h)
  exact (eventually_mem_nhdsWithin.and h').exists

theorem curve_lower {L t r : ℝ} (hL : 0 < L) (h : r < curve L t) :
    ∃ a v : ℝ, 1 < a ∧ t < exp 1*a*L ∧ exp 1*a*L < v ∧ r < profile L a * v^(1-a) := by
  have hex : ∃ b : ℝ, 1 ≤ b ∧ t ≤ exp 1 * b * L ∧ r < exp 1 * b * L * exp (-b) := by
    unfold curve at h
    split at h
    · next ht =>
      refine ⟨1,le_rfl,by simpa using ht,?_⟩
      rw [mul_one, exp_neg, mul_comm (exp 1) L, mul_assoc, mul_inv_cancel₀ (exp_pos 1).ne', mul_one]
      exact h
    · next ht =>
      have he : exp 1 * (t / (exp 1 * L)) * L = t := by field_simp; ring
      refine ⟨t/(exp 1*L), (one_le_div (by positivity : 0 < exp 1 * L)).mpr
        (le_of_not_ge ht), he.ge, ?_⟩
      rwa [he, ← neg_div]
  obtain ⟨b,hb,hbt,hbr⟩ := hex
  obtain ⟨a,ha,har⟩ := above (f := fun x => exp 1 * x * L * exp (-x)) (x := b)
    (by fun_prop) hbr
  have hpos : 0 < a := zero_lt_one.trans (hb.trans_lt ha)
  rw [← at_radius hL hpos] at har
  have hp : 0 < exp 1 * a * L := by positivity
  obtain ⟨v,hv,hvr⟩ := above (f := fun x : ℝ => profile L a * x^(1-a)) (x := exp 1 * a * L)
    (continuousAt_const.mul (continuousAt_id.rpow_const (Or.inl hp.ne'))) har
  exact ⟨a,v,hb.trans_lt ha,hbt.trans_lt
    (mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left ha (exp_pos 1)) hL),hv,hvr⟩

end
end Tilt
