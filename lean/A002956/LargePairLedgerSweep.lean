import A002956.LargePairLedgerSplit

namespace A002956.ProfileRow.LedgerEval
open Finset Balance
noncomputable section
variable {g b : ℕ} {Y : ℕ → ZMod g → Prop} {v : Vec g b}
  {L : List (Slot g b)} {i : Slot g b}

def Correct (Y : ℕ → ZMod g → Prop) (L : List (Slot g b)) :=
  ∀ (v : Vec g b) (m : ℕ) (X : Bits), safe Y v → (∀ j, v j ≤ g+b) →
    (∀ j∈L, v j=0) → mass v + m = b → (∀ a c, X a c=true ↔ bad Y v a c) →
    Nat.card (Tail Y v L) = sweep L m X

theorem copies_correct (step : Correct Y L) (hi : i∉L) (k : ℕ)
    (v : Vec g b) (m : ℕ) (X : Bits) (hs : safe Y v) (hv : ∀ j, v j ≤ g+b)
    (hz : ∀ j∈L, v j=0) (hm : mass v + m = b) (hx : ∀ a c, X a c=true ↔ bad Y v a c)
    (hk : v i+k=g+b) :
    Nat.card (Tail Y v (i::L)) = copies (wt i) (slotColor i) (sweep L) k m X := by
  induction k generalizing v m X with
  | zero =>
    haveI : IsEmpty (Tail Y (v+Pi.single i 1) (i::L)) :=
      ⟨fun w => by have := (necessary w).1; omega⟩
    rw [recursive Y v hi,step v m X hs hv hz hm hx,copies]
    simp
  | succ k ih =>
    rw [recursive Y v hi,step v m X hs hv hz hm hx,copies]
    congr 1
    split
    · next h =>
      haveI : IsEmpty (Tail Y (v+Pi.single i 1) (i::L)) := by
        constructor
        intro w
        obtain ⟨_,ha,hb⟩ := necessary w
        rcases h with h|h
        · omega
        · exact (safe_add hs i).mp hb ((hx _ _).mp h)
      simp
    · next h =>
      push_neg at h
      refine ih _ _ _ ((safe_add hs i).mpr ?_) ?_ ?_ ?_ ?_ ?_
      · intro hh; exact h.2 ((hx _ _).mpr hh)
      · intro j
        by_cases he : j=i
        · subst j; simp; omega
        · simpa [Pi.single_eq_of_ne he] using hv j
      · intro j hj
        have he : j≠i := fun e => hi (e ▸ hj)
        simp [Pi.single_eq_of_ne he,hz j hj]
      · rw [mass_add]; omega
      · intro a c
        rw [push,Bool.or_eq_true,hx,hx,bad_add]
      · simp; omega

theorem sweep_correct (Y : ℕ → ZMod g → Prop) (L : List (Slot g b)) (hl : L.Nodup) :
    Correct Y L := by
  induction L with
  | nil =>
    intro v m X hs hv _ hm _
    exact empty hs hv m hm
  | cons i L ih =>
    obtain ⟨hi,hl⟩ := List.nodup_cons.mp hl
    intro v m X hs hv hz hm hx
    rw [sweep]
    exact copies_correct (ih hl) hi (g+b) v m X hs hv
      (fun j h => hz j (List.mem_cons_of_mem i h)) hm hx (by rw [hz i (by simp),zero_add])

end
end A002956.ProfileRow.LedgerEval
