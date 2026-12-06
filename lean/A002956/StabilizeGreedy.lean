import A002956.ShapeHorizontal

namespace A002956.Shape
open Finset
noncomputable section

variable {α Q : Type*} [DecidableEq α] [AddCommGroup Q]

/-- The subgroup of all translations preserving a finite set. -/
def periods (D : Finset Q) : AddSubgroup Q where
  carrier := {x | ∀ y : Q, y∈D ↔ y+x∈D}
  zero_mem' := by intro y; simp
  add_mem' := by
    intro a b ha hb y
    rw [← add_assoc]
    exact (ha y).trans (hb (y+a))
  neg_mem' := by
    intro a ha y
    simpa using (ha (y + -a)).symm

theorem period_of_closed {D : Finset Q} {x : Q} (h : ∀ y ∈ D, y+x ∈ D) :
    x ∈ periods D := by
  classical
  have he : D.image (· + x) = D := by
    apply eq_of_subset_of_card_le
    · intro y hy
      obtain ⟨u,hu,rfl⟩ := mem_image.mp hy
      exact h u hu
    · rw [card_image_of_injective _ (fun _ _ he => add_right_cancel he)]
  intro y
  refine ⟨h y,fun hy => ?_⟩
  rw [← he] at hy
  obtain ⟨u,hu,heq⟩ := mem_image.mp hy
  exact (add_right_cancel heq) ▸ hu

/-- At most |Q|−1 selected indices suffice to realize every element of a
subgroup containing all unselected labels. The maximality argument is
the greedy growth process with its stopping criterion built into the set. -/
theorem greedy [Finite Q] (f : α → Q) (Y : Finset α) :
    ∃ E ⊆ Y, E.card < Nat.card Q ∧ ∃ K : AddSubgroup Q,
      (∀ i ∈ Y \ E, f i ∈ K) ∧ (∀ x ∈ K, ∃ V ⊆ E, ∑ i ∈ V, f i = x) := by
  classical
  letI := Fintype.ofFinite Q
  let D (A : Finset α) := A.powerset.image (fun T => ∑ i ∈ T, f i)
  have zero (A : Finset α) : 0 ∈ D A :=
    mem_image.mpr ⟨∅,mem_powerset.mpr (empty_subset _),sum_empty⟩
  let good := Y.powerset.filter (fun E => E.card < (D E).card)
  have start : ∅ ∈ good := by
    exact mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _),
      by rw [card_empty]; exact card_pos.mpr ⟨0,zero _⟩⟩
  obtain ⟨E,hE,hmax⟩ := exists_max_image good Finset.card ⟨∅,start⟩
  obtain ⟨hY,hlt⟩ := mem_filter.mp hE
  have sub := mem_powerset.mp hY
  refine ⟨E,sub,hlt.trans_le ?_,periods (D E),?_,?_⟩
  · rw [Nat.card_eq_fintype_card]
    exact card_le_univ _
  · intro i hi
    obtain ⟨hiY,hiE⟩ := mem_sdiff.mp hi
    apply period_of_closed
    intro y hy
    by_contra bad
    have he : D E ⊂ D (insert i E) := by
      constructor
      · intro z hz
        obtain ⟨U,hU,rfl⟩ := mem_image.mp hz
        exact mem_image.mpr ⟨U,mem_powerset.mpr ((mem_powerset.mp hU).trans (subset_insert _ _)),rfl⟩
      · intro rev
        apply bad
        obtain ⟨U,hU,rfl⟩ := mem_image.mp hy
        have h := mem_powerset.mp hU
        apply rev
        exact mem_image.mpr ⟨insert i U,mem_powerset.mpr (Finset.insert_subset_insert i h),
          by rw [sum_insert (fun e => hiE (h e)),add_comm]⟩
    have step := card_lt_card he
    have bigger := hmax (insert i E) (mem_filter.mpr
      ⟨mem_powerset.mpr (insert_subset hiY sub),by rw [card_insert_of_not_mem hiE]; omega⟩)
    rw [card_insert_of_not_mem hiE] at bigger
    omega
  · intro x hx
    have h : x ∈ D E := by simpa using (hx 0).mp (zero E)
    obtain ⟨V,hV,he⟩ := mem_image.mp h
    exact ⟨V,mem_powerset.mp hV,he⟩

end
end A002956.Shape
