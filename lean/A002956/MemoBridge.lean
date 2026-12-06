import A002956.Memo
import Mathlib.Data.Finite.Card
import Mathlib.Logic.Equiv.Option

namespace A002956.Memo
noncomputable section

variable {n : ℕ}

/-- Convert the original multiplicity vector to its multiset of residue classes. -/
def bag (v : Counts n) : Multiset (ZMod n) :=
  ∑ i : Fin n, Multiset.replicate (v i) (i.val : ZMod n)

theorem bag_sum (v : Counts n) : (bag v).sum = (weight v : ZMod n) := by
  change Multiset.sumAddMonoidHom (bag v) = _
  rw [bag,map_sum]
  simp only [weight,Nat.cast_sum,Nat.cast_mul,Multiset.coe_sumAddMonoidHom,
    Multiset.sum_replicate,nsmul_eq_mul,mul_comm]

def vector (S : Multiset (ZMod n)) : Counts n := fun i => S.count (i.val : ZMod n)

theorem vector_bag (v : Counts n) : vector (bag v) = v := by
  have hi : Function.Injective (fun i : Fin n => (i.val : ZMod n)) := by
    intro i j h
    apply Fin.ext
    simpa only [ZMod.val_natCast_of_lt i.isLt,ZMod.val_natCast_of_lt j.isLt] using
      congrArg ZMod.val h
  funext i
  simp only [vector,bag,Multiset.count_sum',Multiset.count_replicate,
    show ∀ i j : Fin n, (i.val : ZMod n) = (j.val : ZMod n) ↔ i=j from
      fun _ _ => hi.eq_iff]
  simp

theorem bag_injective : Function.Injective (@bag n) :=
  Function.LeftInverse.injective vector_bag

theorem bag_eq_zero {v : Counts n} : bag v = 0 ↔ v = 0 := by
  have h0 : bag (0 : Counts n) = 0 := by simp [bag]
  rw [←h0,bag_injective.eq_iff]

variable [NeZero n]

theorem bag_vector (S : Multiset (ZMod n)) : bag (vector S) = S := by
  apply Multiset.count_injective
  funext x
  have h := congrFun (vector_bag (vector S)) (⟨x.val,ZMod.val_lt x⟩ : Fin n)
  simpa only [vector,ZMod.natCast_zmod_val] using h

theorem bag_le {u v : Counts n} : bag u ≤ bag v ↔ u ≤ v := by
  constructor
  · intro h
    have he : vector (bag u) ≤ vector (bag v) := fun _ => Multiset.le_iff_count.mp h _
    rwa [vector_bag,vector_bag] at he
  · intro h
    apply Multiset.le_iff_count.mpr
    intro x
    have he := show vector (bag u) ≤ vector (bag v) by rwa [vector_bag,vector_bag]
    simpa only [vector,ZMod.natCast_zmod_val] using he ⟨x.val,ZMod.val_lt x⟩

theorem atom_bag (v : Counts n) : Atom (bag v) ↔ IsAtom v := by
  simp only [Atom,Closes,Ne,bag_eq_zero,bag_sum,ZMod.natCast_zmod_eq_zero_iff_dvd,IsAtom]
  refine and_congr_right fun _ => and_congr_right fun _ => ⟨?_,?_⟩
  · intro h w hw hn hd
    by_contra hne
    exact h (bag w) (lt_of_le_of_ne (bag_le.mpr hw) (fun e => hne (bag_injective e)))
      (mt bag_eq_zero.mp hn) (by rwa [bag_sum,ZMod.natCast_zmod_eq_zero_iff_dvd])
  · intro h S hs hn hd
    obtain ⟨w,rfl⟩ := (Function.RightInverse.surjective bag_vector) S
    rw [bag_sum,ZMod.natCast_zmod_eq_zero_iff_dvd] at hd
    exact hs.ne (congrArg bag (h w (bag_le.mp hs.le) (mt bag_eq_zero.mpr hn) hd))

def atomEquiv (n : ℕ) [NeZero n] :
    {v : Counts n // IsAtom v} ≃ {S : Multiset (ZMod n) // Atom S} :=
  Equiv.subtypeEquiv (⟨bag,vector,vector_bag,bag_vector⟩ : Counts n ≃ Multiset (ZMod n))
    (fun v => (atom_bag v).symm)

theorem card_atoms (n : ℕ) (hn : 0<n) : Nat.card {S : Multiset (ZMod n) // Atom S} = a n := by
  letI : NeZero n := ⟨hn.ne'⟩
  exact Nat.card_congr (atomEquiv n).symm

theorem count_atoms (n : ℕ) (hn : 0<n) :
    count (fun x : ZMod n => x=0) 0 (fun _ => True) = a n := by
  rw [←card_atoms n hn]
  exact Nat.card_congr (Equiv.subtypeEquivRight fun _ => and_iff_right trivial)

theorem atom_zero {G : Type*} [AddCommGroup G] : Atom ({0} : Multiset G) :=
  ⟨Multiset.singleton_ne_zero _,by simp,fun _ h hn => (hn (Multiset.lt_singleton.mp h)).elim⟩

theorem atom_zero_mem {G : Type*} [AddCommGroup G] {S : Multiset G} (hs : Atom S) :
    0 ∈ S ↔ S = {0} := by
  refine ⟨fun h => ?_,fun h => by simp [h]⟩
  by_contra he
  exact hs.2.2 {0} (lt_of_le_of_ne (Multiset.singleton_le.mpr h) (Ne.symm he))
    (Multiset.singleton_ne_zero _) (by simp)

/-- The algorithm excludes the label zero. Exactly one atom is lost. -/
theorem count_nonzero (n : ℕ) (hn : 0<n) :
    count (fun x : ZMod n => x=0) 0 (fun S => 0 ∉ S) + 1 = a n := by
  classical
  letI : NeZero n := ⟨hn.ne'⟩
  let Z : {S : Multiset (ZMod n) // Atom S} := ⟨{0},atom_zero⟩
  let X := Answers (fun x : ZMod n => x=0) 0 (fun S => 0 ∉ S)
  haveI : Finite X := finite_answers (V:=fun x : ZMod n => x=0) rfl 0 (fun S => 0 ∉ S)
  let e : X ≃ {s // s ≠ Z} :=
    { toFun := fun s => ⟨⟨s.val,s.property.2⟩,fun h =>
        s.property.1 ((atom_zero_mem s.property.2).mpr (congrArg Subtype.val h))⟩
      invFun := fun s => ⟨s.val.val,fun h =>
        s.property (Subtype.ext ((atom_zero_mem s.val.property).mp h)),s.val.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  change Nat.card X + 1 = _
  rw [←Finite.card_option,←card_atoms n hn]
  exact Nat.card_congr ((Equiv.optionCongr e).trans (Equiv.optionSubtypeNe Z))

end
end A002956.Memo
