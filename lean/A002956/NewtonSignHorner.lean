import A002956.ShearHorner

namespace A002956.Cubic
open Finset Transfer ProfileRow Balance
noncomputable section
variable {R : Type*} [CommRing R] {b : ℕ} (z : R)

private def tag : Fin b ≃ Shear.Idx 1 b :=
  ⟨fun i => (i,0), Prod.fst, fun _ => rfl, fun _ => Prod.ext rfl (Subsingleton.elim _ _)⟩

private def liftPos : Pos b ≃ Shear.Pos 1 b :=
  Equiv.piCongr tag (fun _ => Equiv.refl _)

private theorem lift_val (x : Pos b) (i : Fin b) :
    (liftPos x (tag i)).val = (x i).val := by
  rw [liftPos, Equiv.piCongr_apply_apply]; rfl

private theorem lift_reach (x : Pos b) : Shear.reach (liftPos x) = reach x := by
  funext m r
  apply propext
  let e : (Fin b → ℕ) ≃ (Shear.Idx 1 b → ℕ) := Equiv.arrowCongr tag (Equiv.refl _)
  unfold Shear.reach reach
  refine and_congr Iff.rfl (e.exists_congr_right.symm.trans ?_)
  apply exists_congr
  intro a
  rw [← tag.forall_congr_right,← Equiv.sum_comp tag]
  have h (i : Fin b) : e a (tag i) = a i := by simp [e]
  simp only [h,lift_val,show ∀ i : Fin b, (tag i).1=i from fun _ => rfl,
    Subsingleton.elim (∑ i, (e a i : ZMod 1)*i.2.val) r,and_true]

/-- Forget the unique colour in the general product formula. -/
theorem horner_row_one (b : ℕ) :
    horner z (rowPoly 1 b) = ∑ x : Pos b, (∏ i, wt z i (x i).val) *
      (Nat.card {v : Ledger 1 b // Admissible (reach x) v} : R) := by
  rw [Shear.horner_row,← Equiv.sum_comp liftPos]
  refine sum_congr rfl fun x _ => ?_
  rw [Shear.weight,← Equiv.prod_comp tag,lift_reach]
  simp only [lift_val]
  rfl

end
end A002956.Cubic
