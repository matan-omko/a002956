import A002956.Descent
import A002956.Kernel
import A002956.Sparse

namespace A002956.DeepPointed
open Records Finset
noncomputable section
variable {g : ℕ}

def Largest (v : Counts g) : Prop :=
  ∀ i : Fin g, v i ≠ 0 → i.val ≤ (-(weight v:ZMod g)).val

/-- The empty vector closes at zero, producing the singleton zero atom. -/
def closing (hg : 0<g) (v : Counts g) : Fin g :=
  ⟨(-(weight v:ZMod g)).val,by
    letI : NeZero g := ⟨hg.ne'⟩
    exact ZMod.val_lt _⟩

theorem close_atom (hg : 0<g) {v : Counts g} (hv : ZeroFree v) :
    IsAtom (v + oneCopy (closing hg v)) := by
  letI : NeZero g := ⟨hg.ne'⟩
  apply closing_atom hv
  rw [← ZMod.natCast_zmod_eq_zero_iff_dvd,weight_add,weight_oneCopy,Nat.cast_add,
    closing,ZMod.natCast_zmod_val,add_neg_cancel]

theorem close_unique (hg : 0<g) {v : Counts g} {i : Fin g}
    (h : IsAtom (v+oneCopy i)) : closing hg v = i := by
  letI : NeZero g := ⟨hg.ne'⟩
  have e := (ZMod.natCast_zmod_eq_zero_iff_dvd _ g).mpr h.2.1
  rw [weight_add,weight_oneCopy,Nat.cast_add] at e
  apply Fin.ext
  change (-(weight v:ZMod g)).val = i.val
  rw [← eq_neg_of_add_eq_zero_right e, ZMod.val_natCast, Nat.mod_eq_of_lt i.isLt]

theorem cut (A : Atom g) {i : Fin g} (hi : i ∈ Sparse.support A.val) :
    A.val - oneCopy i + oneCopy i = A.val := by
  have hp := (mem_filter.mp hi).2
  funext j
  by_cases h : j=i
  · subst j; simp [oneCopy]; omega
  · simp [oneCopy,Pi.single_eq_of_ne h]

theorem cut_free (A : Atom g) {i : Fin g} (hi : i ∈ Sparse.support A.val) :
    ZeroFree (A.val - oneCopy i) := by
  intro w hw hd
  by_contra hn
  have he := A.property.2.2 w (hw.trans (fun j => Nat.sub_le _ _)) hn hd
  have hh := hw i
  rw [he] at hh
  have hp := (mem_filter.mp hi).2
  simp [oneCopy] at hh
  omega

theorem cut_close (hg : 0<g) (A : Atom g) {i : Fin g} (hi : i ∈ Sparse.support A.val) :
    closing hg (A.val-oneCopy i) = i :=
  close_unique hg ((cut A hi).symm ▸ A.property)

theorem inserted (v : Counts g) (i : Fin g) : i ∈ Sparse.support (v+oneCopy i) := by
  simp [Sparse.support,oneCopy]

theorem length_lt (hg : 0<g) {v : Counts g} (hv : ZeroFree v) :
    (∑ i, v i) < g := by
  classical
  letI : NeZero g := ⟨hg.ne'⟩
  let i := closing hg v
  let A : Atom g := ⟨v+oneCopy i,close_atom hg hv⟩
  let t : Occ A := ⟨i,⟨0,by simp [A,oneCopy]⟩⟩
  have free (U : Finset (Occ A)) (hu : U ⊆ univ.erase t) (he : ∑ j ∈ U, label A j = 0) :
      U = ∅ := by
    rcases occurrence_minimal A U he with h|h
    · exact h
    · exact False.elim ((mem_erase.mp (hu (h.symm ▸ mem_univ t))).1 rfl)
  obtain ⟨T,ht,_⟩ := LiftedParts.partial_sums (univ.erase t) (label A) free
  have hh := card_le_univ T
  rw [ht,card_erase_add_one (mem_univ _),card_univ,ZMod.card] at hh
  simpa [Occ,Fintype.card_sigma,A,sum_add_distrib,oneCopy,Pi.single_apply] using hh

abbrev Marked (g : ℕ) := {p : Atom g × Fin g // p.2 ∈ Sparse.support p.1.val}

def mark (hg : 0<g) (v : {v : Counts g // ZeroFree v}) : Marked g :=
  ⟨(⟨_,close_atom hg v.property⟩,closing hg v.val),inserted _ _⟩

def removeMark (p : Marked g) : {v : Counts g // ZeroFree v} :=
  ⟨p.val.1.val-oneCopy p.val.2,cut_free p.val.1 p.property⟩

/-- Mark one occupied residue, independent of its multiplicity. -/
def pointed (hg : 0<g) :
    {v : Counts g // ZeroFree v} ≃ Σ A : Atom g, ↥(Sparse.support A.val) := by
  let e : {v : Counts g // ZeroFree v} ≃ Marked g :=
    { toFun := mark hg
      invFun := removeMark
      left_inv := by
        intro v
        apply Subtype.ext
        funext j
        exact Nat.add_sub_cancel _ _
      right_inv := by
        intro p
        have hc := cut_close hg p.val.1 p.property
        refine Subtype.ext (Prod.ext (Subtype.ext ?_) hc)
        change p.val.1.val - oneCopy p.val.2 +
          oneCopy (closing hg (p.val.1.val - oneCopy p.val.2)) = p.val.1.val
        rw [hc,cut p.val.1 p.property] }
  exact e.trans (Equiv.subtypeProdEquivSigmaSubtype
    (fun A : Atom g => fun i : Fin g => i ∈ Sparse.support A.val))

theorem support_sum (hg : 0<g) :
    letI := Fintype.ofFinite (Atom g)
    Nat.card {v : Counts g // ZeroFree v} = ∑ A : Atom g, (Sparse.support A.val).card := by
  classical
  letI := Fintype.ofFinite (Atom g)
  rw [Nat.card_congr (pointed hg),Nat.card_sigma]
  simp

theorem support_nonempty (A : Atom g) : (Sparse.support A.val).Nonempty := by
  by_contra he
  apply A.property.1
  funext i
  exact of_not_not fun h => he ⟨i,mem_filter.mpr ⟨mem_univ _,h⟩⟩

def top (A : Atom g) := (Sparse.support A.val).max' (support_nonempty A)

theorem top_mem (A : Atom g) : top A ∈ Sparse.support A.val := max'_mem _ _

abbrev Canonical (g : ℕ) := {v : Counts g // ZeroFree v ∧ Largest v}

def closeTop (hg : 0<g) (v : Canonical g) : Atom g := ⟨_,close_atom hg v.property.1⟩

theorem top_close (hg : 0<g) (v : Canonical g) :
    top (closeTop hg v) = closing hg v.val := by
  apply le_antisymm
  · let i := top (closeTop hg v)
    by_cases hi : i = closing hg v.val
    · exact hi.le
    have hh := (mem_filter.mp (top_mem (closeTop hg v))).2
    change (v.val + oneCopy (closing hg v.val)) i ≠ 0 at hh
    simp [oneCopy,Pi.single_eq_of_ne hi] at hh
    exact v.property.2 i hh
  · exact le_max' _ _ (inserted _ _)

def dropTop (hg : 0<g) (A : Atom g) : Canonical g :=
  ⟨A.val - oneCopy (top A),cut_free A (top_mem A),by
    intro j hj
    change j.val ≤ (closing hg (A.val - oneCopy (top A))).val
    rw [cut_close hg A (top_mem A)]
    have hmem : j ∈ Sparse.support A.val := by
      refine mem_filter.mpr ⟨mem_univ _,?_⟩
      intro h
      simp [h] at hj
    exact le_max' _ _ hmem⟩

/-- The largest occupied label is deterministic even when repeated. -/
def largest_equiv (hg : 0<g) : Canonical g ≃ Atom g :=
  { toFun := closeTop hg
    invFun := dropTop hg
    left_inv := by
      intro v
      apply Subtype.ext
      change v.val + oneCopy (closing hg v.val) - oneCopy (top (closeTop hg v)) = v.val
      rw [top_close]
      exact funext fun j => Nat.add_sub_cancel _ _
    right_inv := by
      intro A
      apply Subtype.ext
      change A.val - oneCopy (top A) +
        oneCopy (closing hg (A.val-oneCopy (top A))) = A.val
      rw [cut_close hg A (top_mem A),cut A (top_mem A)] }

theorem largest_count (hg : 0<g) :
    a g = Nat.card {v : Counts g // ZeroFree v ∧ Largest v} :=
  (Nat.card_congr (largest_equiv hg)).symm

end
end A002956.DeepPointed
