import A002956.LargePairLedgerBase

namespace A002956.ProfileRow.LedgerEval
open Finset Balance
noncomputable section
variable {g b : ℕ} {Y : ℕ → ZMod g → Prop} {v : Vec g b}
  {L : List (Slot g b)} {i : Slot g b}

def combine (Y : ℕ → ZMod g → Prop) (v : Vec g b) (i : Slot g b) (L : List (Slot g b)) :
    Tail Y v L ⊕ Tail Y (v+Pi.single i 1) (i::L) → Tail Y v (i::L)
  | .inl w => ⟨w.val,w.property.1,w.property.2.1,w.property.2.2.1,
      fun j hj => w.property.2.2.2 j (fun h => hj (List.mem_cons_of_mem _ h))⟩
  | .inr w => ⟨w.val+Pi.single i 1,by
      rw [← add_assoc,add_right_comm]
      refine ⟨w.property.1,w.property.2.1,w.property.2.2.1,?_⟩
      intro j hj
      have ne : j≠i := fun h => hj (List.mem_cons.mpr (.inl h))
      simp [Pi.single_eq_of_ne ne,w.property.2.2.2 j hj]⟩

theorem split_tail (Y : ℕ → ZMod g → Prop) (v : Vec g b) (hi : i∉L) :
    Function.Bijective (combine Y v i L) := by
  constructor
  · rintro (a|a) (b|b) e <;> have hh := congrArg Subtype.val e
    · exact congrArg Sum.inl (Subtype.ext hh)
    · have h := congrFun hh i
      change a.val i = b.val i + (Pi.single i 1 : Slot g _ → ℕ) i at h
      simp [a.property.2.2.2 i hi] at h
    · have h := congrFun hh i
      change a.val i + (Pi.single i 1 : Slot g _ → ℕ) i = b.val i at h
      simp [b.property.2.2.2 i hi] at h
    · change a.val+Pi.single i 1 = b.val+Pi.single i 1 at hh
      exact congrArg Sum.inr (Subtype.ext (add_right_cancel hh))
  · intro w
    by_cases h : w.val i=0
    · refine ⟨.inl ⟨w.val,w.property.1,w.property.2.1,w.property.2.2.1,?_⟩,rfl⟩
      intro j hj
      by_cases hi : j=i
      · subst j; exact h
      exact w.property.2.2.2 j (by simp [hi,hj])
    · let u := w.val-Pi.single i (1:ℕ)
      have eq : u+Pi.single i 1=w.val := by
        funext j
        by_cases hj : j=i
        · subst j; simp [u]; omega
        · simp [u,Pi.single_eq_of_ne hj]
      refine ⟨.inr ⟨u,?_⟩,Subtype.ext eq⟩
      rw [add_right_comm,add_assoc,eq]
      refine ⟨w.property.1,w.property.2.1,w.property.2.2.1,?_⟩
      intro j hj
      simp [u,w.property.2.2.2 j hj]

theorem recursive (Y : ℕ → ZMod g → Prop) (v : Vec g b) (hi : i∉L) :
    Nat.card (Tail Y v (i::L)) =
      Nat.card (Tail Y v L) + Nat.card (Tail Y (v+Pi.single i 1) (i::L)) := by
  rw [← Nat.card_sum]
  exact (Nat.card_congr (Equiv.ofBijective _ (split_tail Y v hi))).symm

theorem necessary (w : Tail Y (v+Pi.single i 1) (i::L)) :
    v i<g+b ∧ mass v + wt i ≤ b ∧ safe Y (v+Pi.single i 1) := by
  have h := w.property.2.2.1 i
  simp only [Pi.add_apply,Pi.single_eq_same] at h
  refine ⟨by omega,?_,fun u hu => w.property.1 u (hu.trans le_self_add)⟩
  rw [← mass_add]
  apply le_trans _ w.property.2.1.le
  exact sum_le_sum (fun j _ => Nat.mul_le_mul_left _ (Nat.le_add_right _ _))

theorem empty (hs : safe Y v) (hv : ∀ i, v i≤g+b) (m : ℕ) (hm : mass v+m=b) :
    Nat.card (Tail Y v [])=if m=0 then 1 else 0 := by
  have zero (w : Tail Y v []) : w.val=0 :=
    funext fun j => w.property.2.2.2 j (by simp)
  split
  · next h =>
    subst m
    exact Nat.card_eq_one_iff_unique.mpr
      ⟨⟨fun a b => Subtype.ext ((zero a).trans (zero b).symm)⟩,
        ⟨⟨0,by simp [hs,hv,show mass v=b by omega]⟩⟩⟩
  · next h =>
    haveI : IsEmpty (Tail Y v []) := ⟨fun w => by
      have e := w.property.2.1
      rw [zero w,add_zero] at e
      omega⟩
    simp

end
end A002956.ProfileRow.LedgerEval
