import ScalarObstruction
import TailDesign

/-! # What a constant coefficient shift preserves

Adding one fixed function changes the scaled residual on a moving tail.
The available information, all fixed-order radii and the positive term
in a Gevrey-half comparison can nevertheless stay unchanged.
-/
namespace ScalarObstruction
noncomputable section
open Real Filter Minimax AsymptoticMinimax FiberMinimax A002956.PolarEnvelope
open scoped Topology

variable {T : ℝ} {F : ℕ → ℝ} {c : ℕ → ℕ → ℝ} {s N : ℕ} {D : Dictionary}

def shifted (T : ℝ) (c : ℕ → ℕ → ℝ) (i n : ℕ) := c i n + a T i
def target (T : ℝ) (F : ℕ → ℝ) (n : ℕ) := F n + R T 0 n
abbrev scale := power (1/4)

theorem shift_info (h : SameInfo D c s) : SameInfo D (shifted T c) s := by
  intro x y
  simpa only [shifted,add_left_inj] using h x y

theorem shift_floor {α : Type*} (W : ℕ → α) :
    Joint.radius W (shifted T c s) N = Joint.radius W (c s) N := by
  simp only [Joint.radius,FiberMinimax.radius,FiberMinimax.gaps,shifted,
    add_sub_add_right_eq_sub]

theorem shift_residual (hT : 0 < T) {n : ℕ} (hn : 0 < n) :
    topResidual scale (shifted T c) s (target T F) n =
    topResidual scale c s F n + R T s n := by
  have hp (i : ℕ) : scale i n = (X n ^ i)⁻¹ := by
    rw [scale,power,one_div,inv_pow,X,sqrt_eq_rpow,sqrt_eq_rpow,
      ← Real.rpow_mul (by positivity)]
    norm_num
  have he := expansion hT s hn
  simp only [div_eq_mul_inv] at he
  simp only [topResidual,shifted,target,hp,add_mul,Finset.sum_add_distrib]
  rw [add_sub_add_comm,he,add_div,div_eq_mul_inv,div_eq_mul_inv]
  have hx : X n ≠ 0 := by unfold X; positivity
  field_simp

theorem shift_fits (hT : 0 < T) (hf : Fits atTop scale s F c) :
    Fits atTop scale s (target T F) (shifted T c) := by
  have hp : Scale atTop scale s := scale_power (by norm_num) _
  have h := (topResidual_limit hp hf).add (limit hT s)
  rw [zero_add] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop 0,hp.ne s le_rfl] with n hn hne
  rw [split_top (fun _ _ => rfl) hne,shift_residual hT hn,shifted,add_sub_add_comm]

/-- The radius compared in the obstruction is itself the attained optimum
over all admissible observation sets for the shifted target. -/
theorem shift_optimum (hT : 0 < T) (hN : 0 < N) (h : SameInfo D c s)
    (hf : Fits atTop scale s F c) (hc : ∃ q : ℕ, 0 < q ∧ Function.Periodic (c s) q) :
    IsLeast (tailBudget D scale s (target T F) N (Design.cost s))
      (Joint.radius (D.observe (Design.design s))
        (fun n => topResidual scale c s F n + R T s n) N) := by
  have he : Joint.radius (D.observe (Design.design s))
      (fun n => topResidual scale c s F n + R T s n) N =
      Joint.radius (D.observe (Design.design s))
        (topResidual scale (shifted T c) s (target T F)) N := by
    unfold Joint.radius
    congr 1
    exact funext fun n => (shift_residual hT (hN.trans_le n.property)).symm
  rw [he]
  apply (shift_info h).exact_design (scale_power (by norm_num) s) (shift_fits hT hf)
  · obtain ⟨q,hq,hp⟩ := hc
    exact ⟨q,hq,fun n => congrArg (fun t => t + a T s) (hp n)⟩
  · intro n hn
    have : 0 < n := hN.trans_le hn
    unfold power
    positivity

/-- The same positive sequence S still supplies the comparison. -/
theorem shift_profile (hT : 0 < T) {S : ℕ → ℝ} {C : ℝ} (hC : 0 < C)
    (he : ∀ s : ℕ, 0 < s → ∀ n : ℕ, 0 < n →
      |topResidual scale c s F n - X n ^ s * S n| ≤ (C * √(s:ℝ))^s) :
    ∃ B : ℝ, 0 < B ∧ ∀ s : ℕ, 0 < s → ∀ n : ℕ, 0 < n →
      |topResidual scale (shifted T c) s (target T F) n - X n ^ s * S n| ≤
        (B * √(s:ℝ))^s := by
  obtain ⟨A,hA,h⟩ := bounds hT
  refine ⟨2 * max A C,by positivity,fun s hs n hn => ?_⟩
  rw [shift_residual hT hn,add_sub_right_comm]
  apply (abs_add_le _ _).trans
  rw [mul_assoc (2:ℝ),mul_pow (2:ℝ)]
  apply le_trans _ (mul_le_mul_of_nonneg_right
    (le_self_pow₀ (by norm_num : (1:ℝ) ≤ 2) hs.ne') (by positivity))
  rw [two_mul]
  exact add_le_add ((he s hs n hn).trans (pow_le_pow_left₀ (by positivity)
    (mul_le_mul_of_nonneg_right (le_max_right A C) (by positivity)) s))
    (((h s hs n).1.trans (h s hs n).2).trans (pow_le_pow_left₀ (by positivity)
      (mul_le_mul_of_nonneg_right (le_max_left A C) (by positivity)) s))
end
end ScalarObstruction
