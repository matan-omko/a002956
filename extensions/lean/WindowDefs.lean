import CapLarge
import A002956.ShearSigned

namespace A002956.Correction
noncomputable section
open Finset Shear
open scoped Classical
variable {g b m n : ℕ}

def signedDefect (P : ℕ → ℕ → ℝ) (n g b : ℕ) : ℝ :=
  ∑ w : Choice g b, (sign w : ℝ) * P g (n/g+b-Shear.mass w)

def window (P : ℕ → ℕ → ℝ) (m n : ℕ) : ℝ :=
  ∑ g ∈ rows m n, rowWeight n g *
    ((Nat.card {v : Counts g // ZeroFree v} : ℝ) * P g (n/g) +
      ∑ b ∈ defects m g, signedDefect P n g b)

def W (m n : ℕ) := window (fun g k => (partitions g k:ℝ)) m n

def polar (g k : ℕ) : ℝ := ∑ j ∈ range (g+1),
  (if 24*j<g then PositiveStencil.bessel g j (partitions g j) ((k:ℝ)-g/24) else 0)

theorem mass_le_removed (w : Choice g b) (hw : sign w ≠ 0) : Shear.mass w ≤ removed w.1.1 := by
  unfold Shear.mass removed
  apply sum_le_sum
  intro i hi
  apply Nat.mul_le_mul_left
  unfold copies
  apply Nat.add_le_add_left
  have hh : factor w.1.1 i (w.2 i) ≠ 0 := fun he => hw (prod_eq_zero hi he)
  cases he : w.2 i <;> simp [he,factor] at hh ⊢
  split <;> simp_all

theorem sign_bound (w : Choice g b) : |(sign w:ℝ)| ≤ 1 := by
  rw [sign,Int.cast_prod,abs_prod]
  apply prod_le_one (fun _ _ => abs_nonneg _)
  intro i _
  unfold factor
  split_ifs <;> simp

theorem no_underflow (hn : m^2 ≤ n) (hg : g ∈ rows m n) (hb : b ∈ defects m g)
    (w : Choice g b) (hw : sign w ≠ 0) : Shear.mass w ≤ n/g := by
  obtain ⟨hp,hd,_⟩ := row_mem hg
  apply Nat.le_of_mul_le_mul_left _ hp
  rw [Nat.mul_div_cancel' hd]
  apply (Nat.mul_le_mul_left _ ((mass_le_removed w hw).trans (removed_le w.1.1))).trans
  rw [← mul_assoc,←sq,←mul_pow]
  exact (Nat.pow_le_pow_left (defect_le hb) 2).trans hn

theorem shifted_close (hn : m^2 ≤ n) (hg : g ∈ rows m n) (hb : b ∈ defects m g)
    (w : Choice g b) (hw : sign w ≠ 0) :
    |(g:ℝ)*((n/g+b-Shear.mass w : ℕ):ℝ) - n| ≤ (m:ℝ)^2 := by
  obtain ⟨hp,hd,_⟩ := row_mem hg
  have he : (g:ℝ)*((n/g:ℕ):ℝ) = n := by exact_mod_cast Nat.mul_div_cancel' hd
  have h0 := no_underflow hn hg hb w hw
  have hl : g*Shear.mass w ≤ m^2 := by
    apply (Nat.mul_le_mul_left _ ((mass_le_removed w hw).trans (removed_le w.1.1))).trans
    rw [← mul_assoc,←sq,←mul_pow]
    exact Nat.pow_le_pow_left (defect_le hb) 2
  have hr : g*b ≤ m^2 := (defect_le hb).trans (by nlinarith)
  have hl' : (g:ℝ)*Shear.mass w ≤ (m:ℝ)^2 := by exact_mod_cast hl
  have hr' : (g:ℝ)*b ≤ (m:ℝ)^2 := by exact_mod_cast hr
  rw [Nat.cast_sub (by omega : Shear.mass w ≤ n/g+b),Nat.cast_add,abs_le]
  constructor <;> linarith [show 0 ≤ (g:ℝ)*b by positivity,show 0 ≤ (g:ℝ)*Shear.mass w by positivity]

end
end A002956.Correction
