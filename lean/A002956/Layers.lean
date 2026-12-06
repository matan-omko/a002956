import A002956.Restoration

namespace A002956.Layers
open Finset

variable {ι G : Type*} [AddCommGroup G] {q : ℕ}

/-- Every lift in G at each integer weight in the closed interval is a subset sum. -/
def Covers (X : Finset ι) (w : ι → ℤ) (label : ι → G) (proj : G →+ ZMod q)
    (lo hi : ℤ) : Prop :=
  ∀ t : ℤ, lo ≤ t → t ≤ hi → ∀ x : G, proj x = (t : ZMod q) →
    ∃ T ⊆ X, (∑ i ∈ T, w i) = t ∧ (∑ i ∈ T, label i) = x

/-- Adding unused occurrences expands a full interval by their entire mass. -/
theorem extend [DecidableEq ι] (X Y : Finset ι) (w : ι → ℤ) (label : ι → G) (proj : G →+ ZMod q)
    {lo hi : ℤ} (initial : Covers X w label proj lo hi) (apart : Disjoint X Y)
    (small : ∀ i ∈ Y, 0 ≤ w i ∧ w i ≤ hi-lo+1)
    (compat : ∀ i ∈ Y, proj (label i) = (w i : ZMod q)) :
    Covers (X ∪ Y) w label proj lo (hi+∑ i ∈ Y, w i) := by
  classical
  induction Y using Finset.induction_on with
  | empty => simpa using initial
  | insert a Y ha ih =>
    have hsub := Finset.subset_insert a Y
    have core := ih (apart.mono_right hsub) (fun i h => small i (hsub h))
      (fun i h => compat i (hsub h))
    have haX : a ∉ X ∪ Y := by
      simp only [Finset.mem_union,not_or]
      exact ⟨fun h => Finset.disjoint_left.mp apart h (Finset.mem_insert_self _ _),ha⟩
    have bound := small a (Finset.mem_insert_self _ _)
    have hpos := Finset.sum_nonneg (fun i h => (small i (hsub h)).1)
    have hmass : (∑ i ∈ insert a Y, w i) = w a + ∑ i ∈ Y, w i := Finset.sum_insert ha
    intro t tl th x hx
    rw [hmass] at th
    by_cases already : t ≤ hi+∑ i ∈ Y, w i
    · obtain ⟨T,hT,hw,hl⟩ := core t tl already x hx
      exact ⟨T,hT.trans (Finset.union_subset_union_right hsub),hw,hl⟩
    · have back : proj (x-label a) = ((t-w a : ℤ) : ZMod q) := by
        rw [map_sub,hx,compat a (Finset.mem_insert_self _ _),Int.cast_sub]
      obtain ⟨T,hT,hw,hl⟩ := core (t-w a) (by omega) (by omega) _ back
      have haT : a∉T := fun h => haX (hT h)
      refine ⟨insert a T,?_,?_,?_⟩
      · rw [Finset.insert_subset_iff]
        exact ⟨Finset.mem_union_right _ (Finset.mem_insert_self _ _),
          hT.trans (Finset.union_subset_union_right hsub)⟩
      · rw [Finset.sum_insert haT,hw]; omega
      · rw [Finset.sum_insert haT,hl]; abel

/-- Taking complements reflects a full interval across the total mass. -/
theorem reflect (X : Finset ι) (w : ι → ℤ) (label : ι → G) (proj : G →+ ZMod q)
    {lo hi s : ℤ} (core : Covers X w label proj lo hi) (hs : ∑ i ∈ X, w i = s)
    (compat : ∀ i ∈ X, proj (label i) = (w i : ZMod q)) :
    Covers X w label proj (s-hi) (s-lo) := by
  classical
  intro t tl th x hx
  have hproj : proj ((∑ i ∈ X, label i)-x) = ((s-t:ℤ) : ZMod q) := by
    rw [map_sub,map_sum,hx, ← hs,Int.cast_sub,Int.cast_sum]
    congr 1
    exact Finset.sum_congr rfl compat
  obtain ⟨T,hT,hw,hl⟩ := core (s-t) (by omega) (by omega) _ hproj
  refine ⟨X \ T,Finset.sdiff_subset,?_,?_⟩
  · have he := Finset.sum_sdiff hT (f := w)
    rw [hs,hw] at he
    omega
  · have he := Finset.sum_sdiff hT (f := label)
    rw [hl] at he
    exact add_right_cancel (b := (∑ i ∈ X, label i)-x) (he.trans (by abel))

/-- First expand with small duplicates. The enlarged interval then absorbs
all remaining parts. Complementation supplies the far end of the core. -/
theorem full_core [DecidableEq ι] (A B D : Finset ι) (w : ι → ℤ) (label : ι → G) (proj : G →+ ZMod q)
    {lo hi s K : ℤ} (initial : Covers A w label proj lo hi)
    (ab : Disjoint A B) (rest : Disjoint (A∪B) D)
    (wc : ∀ i ∈ (A∪B)∪D, proj (label i) = (w i : ZMod q))
    (small : ∀ i ∈ B, 0≤w i ∧ w i ≤ hi-lo+1)
    (cap : ∀ i ∈ D, 0≤w i ∧ w i ≤ hi+(∑ j ∈ B, w j)-lo+1)
    (total : ∑ i ∈ (A∪B)∪D, w i = s) (left : lo ≤ K)
    (overlap : (∑ i ∈ A, w i) - hi ≤ (hi + ∑ i ∈ B, w i) + (∑ i ∈ D, w i) + 1) :
    Covers ((A∪B)∪D) w label proj K (s-K) := by
  classical
  have mid := extend A B w label proj initial ab small
    (fun i h => wc i (Finset.mem_union_left _ (Finset.mem_union_right _ h)))
  have band := extend (A∪B) D w label proj mid rest cap
    (fun i h => wc i (Finset.mem_union_right _ h))
  have flip := reflect _ w label proj band total wc
  rw [Finset.sum_union rest,Finset.sum_union ab] at total
  intro t tl th x hx
  by_cases ht : t ≤ (hi+(∑ i ∈ B, w i)) + ∑ i ∈ D, w i
  · exact band t (by omega) ht x hx
  · exact flip t (by omega) (by omega) x hx

/-- Among disjoint candidate pairs more numerous than the missing types,
one pair has both types available. -/
theorem intact_pair {α τ : Type*} [Fintype α] (bad : Finset τ) (l r : α → τ)
    (distinct : ∀ i j, l i = l j ∨ l i = r j ∨ r i = l j ∨ r i = r j → i=j)
    (many : bad.card < Fintype.card α) : ∃ i, l i ∉ bad ∧ r i ∉ bad := by
  classical
  by_contra! h
  let pick (i : α) := if l i ∈ bad then l i else r i
  have mem (i : α) : pick i ∈ bad := by
    by_cases hl : l i ∈ bad
    · simp [pick,hl]
    · simpa [pick,hl] using h i hl
  have inj : Function.Injective pick := by
    intro i j e
    apply distinct i j
    dsimp [pick] at e
    split at e <;> split at e <;> tauto
  have hn := Finset.card_le_card (show Finset.univ.image pick ⊆ bad by
    intro t ht
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp ht
    exact mem i)
  rw [Finset.card_image_of_injective _ inj,Finset.card_univ] at hn
  omega

end A002956.Layers
