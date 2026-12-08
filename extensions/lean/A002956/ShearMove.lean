import A002956.ShearDefs
import A002956.TransferOrbit

/-! Adding the mass to every positive colour and subtracting it from the
negative colours preserves admissibility, including the kernel. -/
namespace A002956.Shear
open Finset ProfileRow Balance
open Transfer.Orbit (changeLedger change_color change_mass change_le change_ne)
noncomputable section
variable {g b : ℕ} [NeZero g]

private def step (i : Idx g b) : Idx g b :=
  let c : ZMod g := i.2.val + ((i.1.val+1:ℕ) : ZMod g)
  (i.1,⟨c.val,ZMod.val_lt c⟩)

private theorem step_color (i : Idx g b) :
    ((step i).2.val : ZMod g) = i.2.val + ((i.1.val+1:ℕ) : ZMod g) :=
  ZMod.natCast_zmod_val _

def shear : Equiv.Perm (Idx g b) :=
  Equiv.ofBijective step (Finite.injective_iff_bijective.mp (by
    rintro ⟨i,x⟩ ⟨j,y⟩ h
    have he : i=j := congrArg Prod.fst h
    subst j
    have h' := congrArg (fun p : Idx g b => (p.2.val : ZMod g)) h
    dsimp only at h'
    rw [step_color,step_color,add_left_inj] at h'
    have hy := congrArg ZMod.val h'
    rw [ZMod.val_natCast_of_lt x.isLt,ZMod.val_natCast_of_lt y.isLt] at hy
    exact Prod.ext rfl (Fin.ext hy)))

theorem hs (i : Idx g b) : (shear i).1 = i.1 := rfl

theorem hc (i : Idx g b) :
    ((shear i).2.val : ZMod g) = i.2.val + ((i.1.val+1:ℕ) : ZMod g) := step_color i

private def rotate : Equiv.Perm (Pos g b) :=
  Equiv.piCongr shear (fun _ => Equiv.refl _)

private theorem rot (x : Pos g b) (i : Idx g b) :
    ((rotate x) (shear i)).val = (x i).val := by
  rw [rotate, Equiv.piCongr_apply_apply]; rfl

private theorem reach_rotate (x : Pos g b) (m : ℕ) (r : ZMod g) :
    reach (rotate x) m (r + m) ↔ reach x m r := by
  unfold reach
  let e : Equiv.Perm (Idx g b → ℕ) := Equiv.arrowCongr shear (Equiv.refl _)
  have ht (a : Idx g b → ℕ) (i : Idx g b) : e a (shear i) = a i := by simp [e]
  refine and_congr Iff.rfl (e.exists_congr_right.symm.trans ?_)
  apply exists_congr
  intro a
  rw [← shear.forall_congr_right,← Equiv.sum_comp shear,← Equiv.sum_comp shear
    (fun i : Idx g b => (e a i : ZMod g)*i.2.val)]
  simp only [ht,hs,rot,hc]
  apply and_congr_right
  intro _
  apply and_congr_right
  intro hm
  rw [← hm,Nat.cast_sum]
  simp only [Nat.cast_mul,mul_comm (a _ : ZMod g) _]
  simp only [add_mul,sum_add_distrib,add_left_inj]

private def twist : Equiv.Perm (Ledger g b) := changeLedger (Nat.coprime_one_left g) (-1 : ZMod g).val

private theorem neg_colour (v : Ledger g b) : -tagColor (twist v) = -tagColor v + tagMass v := by
  rw [twist,change_color,ZMod.natCast_zmod_val,Nat.cast_one]
  ring

private theorem adm (x : Pos g b) (v : Ledger g b) :
    Admissible (reach x) v ↔ Admissible (reach (rotate x)) (twist v) := by
  have co (w : Ledger g b) : reach (rotate x) (tagMass (twist w)) (-tagColor (twist w)) ↔
      reach x (tagMass w) (-tagColor w) := by
    rw [neg_colour,twist,change_mass,reach_rotate]
  constructor
  · rintro ⟨hv,hv'⟩
    refine ⟨(change_mass _ _ v).trans hv,?_⟩
    intro w
    obtain ⟨z,rfl⟩ := twist.surjective w
    rw [co,twist,change_le,change_ne]
    exact hv' _
  · rintro ⟨hv,hv'⟩
    rw [twist,change_mass] at hv
    refine ⟨hv,?_⟩
    intro w hw hn
    rw [← co w]
    exact hv' _ ((change_le _ _ w v).mpr hw) ((change_ne _ _ w).mpr hn)

def move : Equiv.Perm (Ticket g b) :=
  Equiv.sigmaCongr rotate (fun x => Equiv.subtypeEquiv twist (adm x))

theorem hm (t : Ticket g b) (i : Idx g b) : ((move t).1 (shear i)).val = (t.1 i).val :=
  rot t.1 i

def colour (t : Ticket g b) : ZMod g := -tagColor t.2.val

theorem hcol (t : Ticket g b) : colour (move t) = colour t + b := by
  change -tagColor (twist t.2.val) = -tagColor t.2.val + b
  rw [neg_colour,t.2.property.1]

end
end A002956.Shear
