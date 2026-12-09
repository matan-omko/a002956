import DesignTail

/-! Every rival tight design that recovers the canonical observations
is itself the canonical design. This needs no nesting hypothesis. -/

namespace Minimax.Design
open Finset
variable {N : ℕ} {S : Finset ℕ}

private theorem at_slot (hS : Covers N S) (hc : S.card ≤ cost N)
    {p e : ℕ} (hp : p.Prime) (hm : p^(e+1) ∈ S) :
    (p,(e+1)/2) ∈ slots N ∧ pick S (p,(e+1)/2) = p^(e+1) := by
  obtain ⟨⟨q,j⟩,hj,he⟩ := surjOn_of_injOn_of_card_le (pick S) (pick_maps hS)
    (pick_inj N S) (hc.trans_eq (card_slots N).symm) hm
  obtain ⟨d,hd,hj'⟩ := pick_exp S q j
  obtain ⟨rfl,rfl⟩ := Nat.Prime.pow_inj (mem_slots.mp hj).1 hp (hd.symm.trans he)
  rw [hj']
  exact ⟨hj,he⟩

/-- The canonical design is the unique most informative minimum cover,
even among designs optimized at just this single cutoff. -/
theorem refines_canonical_iff (D : Dictionary) (hS : Covers N S) (hc : S.card ≤ cost N) :
    Function.FactorsThrough (D.observe (design N)) (D.observe S) ↔ S = design N := by
  constructor
  · intro h
    symm
    refine eq_of_subset_of_card_le ?_ (hc.trans_eq (card_design N).symm)
    intro x hx
    by_contra hn
    let A := design N \ S
    have hA : A.Nonempty := ⟨x,mem_sdiff.mpr ⟨hx,hn⟩⟩
    obtain ⟨hd,hs⟩ := mem_sdiff.mp (max'_mem A hA)
    obtain ⟨⟨p,k⟩,hp,hk⟩ := mem_image.mp hd
    have hp' := (mem_slots.mp hp).1
    change p^(2*k+1) = A.max' hA at hk
    have hseen : Seen S p (2*k+1) :=
      (D.seen_iff S hp' (by omega)).mpr fun _ _ e =>
        D.observe_eq_iff.mp (h e) _ (hk.symm ▸ hd)
    have hnext : p^(2*k+1+1) ∈ S := by
      rcases hseen with hu|hu
      · exact False.elim (hs (hk ▸ hu))
      · exact hu.2.2
    obtain ⟨hslot,hpick⟩ := at_slot hS hc hp' hnext
    rw [show (2*k+1+1)/2=k+1 by omega] at hslot hpick
    have ht : p^(2*(k+1)+1) ∈ A := by
      refine mem_sdiff.mpr ⟨mem_image.mpr ⟨(p,k+1),hslot,rfl⟩,fun hh => ?_⟩
      have hh' := (at_slot hS hc hp' hh).2
      rw [show (2*(k+1)+1)/2=k+1 by omega,hpick] at hh'
      exact (Nat.pow_lt_pow_right hp'.one_lt (by omega : 2*k+1+1 < 2*(k+1)+1)).ne hh'
    have hlt := Nat.pow_lt_pow_right hp'.one_lt (by omega : 2*k+1 < 2*(k+1)+1)
    exact not_le_of_gt hlt ((le_max' A _ ht).trans_eq hk.symm)
  · rintro rfl i j e
    exact e

end Minimax.Design
