import SignedMatch
import StencilLimit
import Application

/-! Uniform principal estimate for the actual signed stencil. Taylor
coefficients are identified after summing, via the fixed-order theorem. -/
namespace A002956.Correction
noncomputable section
open Finset Real Elementary Shear
open scoped Classical
variable {g m q d b : ℕ}

theorem match_defect (hg : 0 < g) (hd : g+2*d ≤ m) (hgq : g ≤ q)
    (hx : 2*(1/√(q:ℝ)) ≤ Power.Gevrey.radius g m)
    (hb : b ∈ defects m g) :
    Matched q d (fun k => Power.prefactor g k * signedDefect partitionPart (g*k) g b)
      (Power.prefactor g q * signedDefect mainTerm (g*q) g b) (64^m*rowError g m q d) := by
  have h := Matched.sum (univ : Finset (Choice g b))
    (F := fun w k => (sign w:ℝ) * (Power.prefactor g k * partitionPart g (k+b-Shear.mass w)))
    (V := fun w => (sign w:ℝ) * (Power.prefactor g q * mainTerm g (q+b-Shear.mass w)))
    (fun w _ => choice_match hg hd hgq hx hb w)
  rw [card_univ] at h
  simp only [signedDefect,Nat.mul_div_cancel_left _ hg,mul_sum,mul_left_comm (Power.prefactor _ _)]
  exact h.mono (mul_le_mul_of_nonneg_right (signed_count hg hb) (error_pos _ _ _ _))

theorem row_match (hg : 0 < g) (hd : g+2*d ≤ m) (hgq : g ≤ q)
    (hx : 2*(1/√(q:ℝ)) ≤ Power.Gevrey.radius g m) :
    Matched q d (frozenRow partitionPart m g) (frozenRow mainTerm m g q)
      (2 * (|lead g| * (2*64*972:ℝ)^m) * ((1/√(q:ℝ))/Power.Gevrey.radius g m)^(d+1)) := by
  have hz := term_match hg hd hgq hx 0 (by simp [Power.Gevrey.window]; positivity)
    q hgq (by simp)
  simp only [add_zero,Int.toNat_natCast] at hz
  have hz' := (hz.mul (Nat.card {v : Counts g // ZeroFree v} : ℝ)).mono
    (mul_le_mul_of_nonneg_right (show |(Nat.card {v : Counts g // ZeroFree v} : ℝ)| ≤ 64^m by
      rw [Nat.abs_cast]; exact kernel_count hg (by omega)) (error_pos _ _ _ _))
  have h := Matched.sum (defects m g)
    (F := fun b k => Power.prefactor g k * signedDefect partitionPart (g*k) g b)
    (V := fun b => Power.prefactor g q * signedDefect mainTerm (g*q) g b)
    (fun _ hb => match_defect hg hd hgq hx hb)
  have ht := (hz'.add h).mul (g:ℝ)⁻¹
  have hc : ((defects m g).card:ℝ) ≤ 2^m := by
    have h1 : (defects m g).card ≤ m := (card_filter_le _ _).trans (by simp [Nat.card_Icc])
    exact_mod_cast h1.trans (Nat.lt_two_pow_self (n:=m)).le
  have herr := error_pos g m q d
  have hb : |(g:ℝ)⁻¹| ≤ 1 := by
    rw [abs_inv,Nat.abs_cast]
    exact inv_le_one_of_one_le₀ (by exact_mod_cast hg)
  have he : |(g:ℝ)⁻¹| * (64^m * rowError g m q d + (defects m g).card * (64^m * rowError g m q d)) ≤
      2 * (|lead g| * (2*64*972:ℝ)^m) * ((1/√(q:ℝ))/Power.Gevrey.radius g m)^(d+1) := by
    apply (mul_le_of_le_one_left (by positivity) hb).trans
    apply (add_le_add (le_mul_of_one_le_left (by positivity)
      (one_le_pow₀ (show (1:ℝ) ≤ 2 by norm_num) (n:=m)))
      (mul_le_mul_of_nonneg_right hc (by positivity))).trans
    unfold rowError
    simp only [mul_pow]
    exact le_of_eq (by ring)
  have heq (P : ℕ → ℕ → ℝ) (k : ℕ) : frozenRow P m g k =
      (g:ℝ)⁻¹ * ((Nat.card {v : Counts g // ZeroFree v} : ℝ) *
      (Power.prefactor g k * P g k) + ∑ b ∈ defects m g,
        Power.prefactor g k * signedDefect P (g*k) g b) := by
    rw [frozenRow,←mul_sum,div_eq_inv_mul,mul_add,mul_left_comm (Power.prefactor _ _)]
  rw [heq,show frozenRow partitionPart m g = _ from funext (heq partitionPart)]
  exact ht.mono he

theorem principal_row {m g q : ℕ} (hg : 0<g) (hgm : g ≤ m) (hgq : g ≤ q)
    (hx : 2*(1/Real.sqrt q) ≤ Power.Gevrey.radius g m) :
    |frozenRow mainTerm m g q - ∑ i ∈ Finset.range ((m-g)/2+1),
       Minimax.A002956Result.rows g i * (1/Real.sqrt q)^i| ≤
    2 * (|Elementary.lead g| * (2*64*972:ℝ)^m) *
      ((1/Real.sqrt q) / Power.Gevrey.radius g m)^((m-g)/2+1) :=
  (row_match (d:=(m-g)/2) hg (by omega) hgq hx).identify
    (Minimax.A002956Result.local_rows g hg _) (stencil_limit hg hgm)
end
end A002956.Correction
