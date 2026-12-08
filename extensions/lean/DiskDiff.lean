import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.Linarith

/-! Forward differences on concentric disks. Each difference consumes a disk of
radius r plus a unit translation. Taking r=L/g compensates for the growth of
the Newton coefficients in the normalized partition series. -/
namespace A002956.Power.Gevrey
open Metric
noncomputable section

def diff (f : ℂ → ℂ) : ℕ → ℂ → ℂ
 | 0, z => f z
 | j+1, z => diff f j (z+1) - diff f j z

theorem diff_disk {f : ℂ → ℂ} {r M : ℝ} (hr : 0 < r) (i : ℕ)
    (hf : ∀ z, ‖z‖ ≤ i*(r+1) → DifferentiableAt ℂ f z ∧ ‖f z‖ ≤ M) :
    ‖diff f i 0‖ ≤ M * r⁻¹ ^ i := by
  have H (j : ℕ) (x : ℂ) (hx : ‖x‖ + j*(r+1) ≤ i*(r+1)) :
      DifferentiableAt ℂ (diff f j) x ∧ ‖diff f j x‖ ≤ M*r⁻¹^j := by
    induction j generalizing x with
    | zero => simpa [diff] using hf x (by simpa using hx)
    | succ j ih =>
      push_cast at hx
      have small (y : ℂ) (hy : y ∈ closedBall x 1) : ‖y‖ ≤ ‖x‖+1 := by
        rw [mem_closedBall,dist_eq_norm] at hy
        linarith [norm_sub_norm_le y x]
      have h1 : x+1 ∈ closedBall x 1 := by simp [mem_closedBall,dist_eq_norm]
      have hd (y : ℂ) (hy : y ∈ closedBall x 1) : DifferentiableAt ℂ (diff f j) y :=
        (ih y (by linarith [small y hy])).1
      have hb (y : ℂ) (hy : y ∈ closedBall x 1) :
          ‖deriv (diff f j) y‖ ≤ M*r⁻¹^j / r := by
        have hz (z : ℂ) (hz : z ∈ closedBall y r) :
            ‖z‖ + j*(r+1) ≤ i*(r+1) := by
          rw [mem_closedBall,dist_eq_norm] at hz
          linarith [norm_sub_norm_le z y,small y hy]
        apply Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hr
        · apply DifferentiableOn.diffContOnCl
          exact fun z h => (ih z (hz z (closure_ball_subset_closedBall h))).1.differentiableWithinAt
        · exact fun z h => (ih z (hz z (sphere_subset_closedBall h))).2
      have h0 : x ∈ closedBall x 1 := by simp
      constructor
      · change DifferentiableAt ℂ (fun x => diff f j (x+1) - diff f j x) x
        exact ((hd _ h1).comp x (differentiableAt_id.add_const (1:ℂ))).sub (hd _ h0)
      · simpa only [diff,add_sub_cancel_left,norm_one,mul_one,pow_succ,←mul_assoc,div_eq_mul_inv]
          using (convex_closedBall x (1:ℝ)).norm_image_sub_le_of_norm_deriv_le hd hb h0 h1
  exact (H i 0 (by simp)).2

end
end A002956.Power.Gevrey
