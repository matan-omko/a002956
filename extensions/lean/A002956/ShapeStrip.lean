import A002956.ShapeBudget

namespace A002956.Shape
open CoreTypes Records Near Descent Finset Filter Asymptotics
noncomputable section
variable {n q m S : ℕ}

/-- The geometric construction may work entirely with distinct labels,
using at most one copy of any residue. -/
def Covers (hd : q∣n) (C : Finset (Fin n)) (lo hi : ℕ) : Prop :=
  ∀ t : ℤ, lo≤t → t≤hi → ∀ x : ZMod n, proj hd x=(t:ZMod q) →
    ∃ T ⊆ C, (∑ i ∈ T, (i.val:ZMod n))=x

theorem realize {a : Atom n} {C : Finset (Fin n)} {hd : q∣n} {lo hi : ℕ}
    (hc : C ⊆ Sparse.support a.val) (cover : Covers hd C lo hi) :
    ∃ U : Finset (Occ a), labels U ⊆ C ∧ Strip hd a U lo hi := by
  classical
  let pick (i : C) : Occ a := ⟨i.val,⟨0,Nat.pos_of_ne_zero (mem_filter.mp (hc i.property)).2⟩⟩
  have inj : Function.Injective pick := by
    intro i j he
    exact Subtype.ext (congrArg (fun z : Occ a => z.1) he)
  refine ⟨univ.image pick,?_,?_⟩
  · intro i hi'
    obtain ⟨v,hu,rfl⟩ := mem_image.mp hi'
    obtain ⟨j,_,rfl⟩ := mem_image.mp hu
    exact j.property
  intro t hl hh x hproj
  obtain ⟨T,ht,hx⟩ := cover t hl hh x hproj
  let f (i : T) : C := ⟨i.val,ht i.property⟩
  have hf : Function.Injective f := fun _ _ he => Subtype.ext (congrArg (fun i : C => i.val) he)
  refine ⟨univ.image (pick ∘ f),?_,?_⟩
  · intro i hi'
    obtain ⟨v,hu,rfl⟩ := mem_image.mp hi'
    exact mem_image_of_mem pick (mem_univ _)
  rw [sum_image (inj.comp hf).injOn,← hx]
  exact sum_coe_sort T (fun i => (i.val:ZMod n))

/-- Labels outside this interval are the only additional losses, apart
from the labels used to cover the strip and one reserved label. -/
def far (q : ℕ) (a : Atom n) (lo hi : ℕ) :=
  (Sparse.support a.val).filter (fun i => (hi:ℤ)-lo+1 < |rep q i.val|)

theorem remainder {a : Atom n} {C : Finset (Occ a)} {lo hi : ℕ}
    (small : (labels C ∪ far q a lo hi).card<m)
    (large : m≤(Sparse.support a.val).card) :
    ∃ X : Finset (Occ a), Disjoint C X ∧ C ∪ X ≠ univ ∧
      (∀ i∈X, |wt q a i|≤(hi:ℤ)-lo+1) ∧ (labels (univ \ X)).card≤m := by
  classical
  let A := labels C ∪ far q a lo hi
  have ns : ¬Sparse.support a.val ⊆ A := fun h => (not_le_of_gt small) (large.trans (card_le_card h))
  obtain ⟨j,hj,notin⟩ := not_subset.mp ns
  let E := insert j A
  let X := univ.filter (fun i : Occ a => i.1 ∉ E)
  have ni (i : Occ a) (h : i∈C) : i.1∈A :=
    mem_union_left _ (mem_image_of_mem (fun i : Occ a => i.1) h)
  refine ⟨X,disjoint_left.mpr (fun i h hi' => (mem_filter.mp hi').2 (mem_insert_of_mem (ni i h))),?_,?_,?_⟩
  · intro he
    let r : Occ a := ⟨j,⟨0,Nat.pos_of_ne_zero (mem_filter.mp hj).2⟩⟩
    have hr : r∈C∪X := he.symm ▸ mem_univ _
    rcases mem_union.mp hr with hr|hr
    · exact notin (ni r hr)
    · exact (mem_filter.mp hr).2 (mem_insert_self _ _)
  · intro i hi'
    apply le_of_not_gt
    intro hb
    have hs : i.1∈Sparse.support a.val := mem_filter.mpr ⟨mem_univ _,
      Nat.ne_of_gt (Nat.zero_lt_of_lt i.2.isLt)⟩
    exact (mem_filter.mp hi').2 (mem_insert_of_mem (mem_union_right _ (mem_filter.mpr ⟨hs,hb⟩)))
  · have sub : labels (univ \ X) ⊆ E := by
      intro i hi'
      obtain ⟨v,hv,rfl⟩ := mem_image.mp hi'
      by_contra h
      exact (mem_sdiff.mp hv).2 (mem_filter.mpr ⟨mem_univ _,h⟩)
    exact (card_le_card sub).trans ((card_insert_le _ _).trans small)

end
end A002956.Shape
