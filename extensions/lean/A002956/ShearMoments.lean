import A002956.ShearSigned
import A002956.ShearMove

/-! The shear permutes the marked expansion. Its displacement in colour
is the exponent of the corresponding monomial. Summing the displacements
with invariant weights avoids decomposing the permutation into orbits. -/
namespace A002956.Shear
open Finset
open scoped Classical
noncomputable section
variable {g b : ℕ} [NeZero g]

private def slide : Equiv.Perm (Choice g b) :=
  Equiv.prodCongr move (Equiv.arrowCongr shear (Equiv.refl _))

private theorem mark_slide (w : Choice g b) (i : Idx g b) :
    (slide w).2 (shear i) = w.2 i := by simp [slide]

private theorem copies_slide (w : Choice g b) (i : Idx g b) :
    copies (slide w).1.1 (slide w).2 (shear i) = copies w.1.1 w.2 i := by
  simp only [copies,mark_slide,show (slide w).1 = move w.1 from rfl,hm]

private theorem sign_slide (w : Choice g b) : sign (slide w) = sign w := by
  rw [sign,← Equiv.prod_comp shear,sign]
  apply prod_congr rfl
  intro i _
  simp only [factor,mark_slide,show (slide w).1 = move w.1 from rfl,hm,hs]

private theorem shift_slide (w : Choice g b) : shift (slide w) = shift w := by
  simp only [shift,mass]
  rw [← Equiv.sum_comp shear]
  simp only [hs,copies_slide]

private def tint (w : Choice g b) : ZMod g :=
  colour w.1 - ∑ i, (copies w.1.1 w.2 i : ZMod g)*i.2.val

private theorem tint_slide (w : Choice g b) : tint (slide w) = tint w + shift w := by
  rw [tint,← Equiv.sum_comp shear]
  simp only [hc,copies_slide]
  rw [show (slide w).1 = move w.1 from rfl,hcol,tint,shift,mass,Int.cast_sub,
    Int.cast_natCast,Int.cast_natCast,Nat.cast_sum]
  simp only [Nat.cast_mul]
  simp only [mul_add,add_mul,sum_add_distrib,mul_comm (copies _ _ _ : ZMod g)]
  ring

theorem weighted_shift_dvd (g b : ℕ) [NeZero g] (f : ℤ → ℤ) :
    (g:ℤ) ∣ ∑ w : Choice g b, shift w * (sign w * f (shift w)) := by
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ g).mp
  have h := Equiv.sum_comp slide
    (fun w : Choice g b => tint w * ((sign w : ZMod g) * f (shift w)))
  simp only [tint_slide,sign_slide,shift_slide, add_mul,sum_add_distrib] at h
  simpa only [Int.cast_sum,Int.cast_mul] using (add_eq_left.mp h)

theorem stencil_dvd (g b j : ℕ) [NeZero g] :
    (g:ℤ) ∣ (j:ℤ) * PowerSeries.coeff ℤ j (Deep.defectTerm g b) := by
  cases j with
  | zero => simp
  | succ j =>
    rw [signed_moment]
    exact weighted_shift_dvd g b (fun s => Ring.choose (s-1) j)

end
end A002956.Shear
