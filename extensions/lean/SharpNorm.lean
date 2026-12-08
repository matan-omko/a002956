import SharpBound
import ScaledHeight
import SharpBlend

/-! Control of the truncated Newton sum in both variables. The disk in the
shift variable has radius 2 L²/g, so a unit forward difference costs g/L.
This cancels the weight in the scaled height estimate exactly. -/

namespace A002956.Power.Gevrey
open Elementary Real Finset
noncomputable section
variable {g d L i : ℕ} {z : ℂ}

private theorem window_budget (hg : 0 < g) (gl : g ≤ L) (hi : i ≤ L) :
    i * ((L:ℝ) / g + 1) ≤ window g L := by
  have gl' : (g:ℝ) ≤ L := by exact_mod_cast gl
  have il : (i:ℝ) ≤ L := by exact_mod_cast hi
  apply (mul_le_mul_of_nonneg_right il (show 0 ≤ (L:ℝ) / g + 1 by positivity)).trans
  unfold window
  rw [div_add_one (by positivity : (g:ℝ) ≠ 0),←mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (by positivity)
  nlinarith

theorem blend_diff (hg : 0 < g) (hd : g + 2*d ≤ L) :
    DifferentiableOn ℂ (blend g d) (Metric.closedBall 0 (radius g L)) := by
  intro z hz'
  have hz : ‖z‖ ≤ radius g L := by simpa using (Metric.mem_closedBall.mp hz')
  have H (i s : ℕ) (hs : i+s ≤ d) :
      DifferentiableAt ℂ (fun w => diff (fun v => germ g d v w) i s) z := by
    induction i generalizing s with
    | zero =>
      have small : ‖(s:ℂ)‖ ≤ window g L := by
        rw [Complex.norm_natCast]
        apply le_trans _ (window_budget (i:=s) hg (by omega) (by omega))
        exact le_mul_of_one_le_right (by positivity) (by simp; positivity)
      exact germ_diff d hg (differentiableAt_const (s:ℂ)) differentiableAt_id
        (disk hg (by omega) small hz).1
    | succ i ih =>
      simpa only [diff,Nat.cast_add,Nat.cast_one] using
        (ih (s+1) (by omega)).sub (ih s (by omega))
  apply DifferentiableAt.differentiableWithinAt
  unfold blend
  apply DifferentiableAt.sum
  intro i hi
  apply (differentiableAt_const _).mul
  simpa only [Nat.cast_zero] using H i 0 (by have := mem_range.mp hi; omega)

theorem blend_bound (hg : 0 < g) (hd : g + 2*d ≤ L) (z : ℂ) (hz : ‖z‖ ≤ radius g L) :
    ‖blend g d z‖ ≤ |lead g| * 72000^L := by
  have lp : 0 < L := by omega
  apply (norm_sum_le _ _).trans
  apply le_trans (b:=∑ _i ∈ range (d+1), |lead g| * 18^L * 2000^L)
  · apply sum_le_sum
    intro i hi
    have il := mem_range.mp hi
    have hdif : ‖diff (fun v => germ g d v z) i 0‖ ≤ |lead g| * 18^L * ((L:ℝ)/g)⁻¹^i := by
      apply diff_disk (by positivity)
      intro v hv
      have hw := hv.trans (window_budget hg (by omega) (by omega))
      exact ⟨germ_diff d hg differentiableAt_id (differentiableAt_const z)
        (disk hg (by omega) hw hz).1, germ_bound hg hd hw hz⟩
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
    apply (mul_le_mul_of_nonneg_left hdif (abs_nonneg _)).trans
    rw [inv_div,mul_left_comm]
    exact mul_le_mul_of_nonneg_left (Deep.scaled_height hg (by omega)) (by positivity)
  rw [sum_const,card_range,nsmul_eq_mul]
  apply (mul_le_mul_of_nonneg_right (count_bound (show d+1≤L by omega)) (by positivity)).trans
  rw [mul_comm, mul_assoc, mul_assoc, ←mul_pow, ←mul_pow]
  norm_num

end
end A002956.Power.Gevrey
