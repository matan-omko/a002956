import A002956.Ratio
namespace A002956.Ratio
open Finset
variable {G : Type*} [Group G] [DecidableEq G] (r : G → ℕ)

/-- No ratio between distinct labels is smaller than the threshold. -/
def Safe (a : G) (S : Finset G) := ∀ x ∈ S, ∀ y ∈ S, x ≠ y → r a ≤ r (x⁻¹*y)

/-- Forbidden neighbors of prefix ties at a fixed threshold. -/
def blocked (a : G) (S : Finset G) (y : G) : Prop :=
  ∃ x ∈ S, r (x⁻¹*y) < r a ∨ r (y⁻¹*x) < r a

theorem safe_union {S T : Finset G} (h : Disjoint S T) (a : G) :
    Safe r a (S ∪ T) ↔ Safe r a S ∧ Safe r a T ∧ ∀ y ∈ T, ¬ blocked r a S y := by
  constructor
  · intro hst
    refine ⟨fun x hx y hy => hst x (mem_union_left _ hx) y (mem_union_left _ hy),
      fun x hx y hy => hst x (mem_union_right _ hx) y (mem_union_right _ hy),?_⟩
    rintro y hy ⟨x,hx,hbad⟩
    have hn : x ≠ y := fun e => disjoint_left.mp h hx (e.symm ▸ hy)
    rcases hbad with hlt|hlt
    · exact (not_lt.mpr (hst x (mem_union_left _ hx) y (mem_union_right _ hy) hn)) hlt
    · exact (not_lt.mpr (hst y (mem_union_right _ hy) x (mem_union_left _ hx) hn.symm)) hlt
  · rintro ⟨hs,ht,hb⟩ x hx y hy hxy
    rcases mem_union.mp hx with hx|hx <;> rcases mem_union.mp hy with hy|hy
    · exact hs x hx y hy hxy
    · exact le_of_not_gt (fun hlt => hb y hy ⟨x,hx,Or.inl hlt⟩)
    · exact le_of_not_gt (fun hlt => hb x hx ⟨y,hy,Or.inr hlt⟩)
    · exact ht x hx y hy hxy

def edges (a : G) (S : Finset G) : ℕ := (S.filter (fun x => x*a ∈ S)).card

private theorem split_target {S T : Finset G} (h : Disjoint S T) (a : G) (B : Finset G) :
    (B.filter (fun x => x*a ∈ S ∪ T)).card =
      (B.filter (fun x => x*a ∈ S)).card + (B.filter (fun x => x*a ∈ T)).card := by
  have hd : Disjoint (B.filter (fun x => x*a ∈ S)) (B.filter (fun x => x*a ∈ T)) :=
    disjoint_left.mpr fun x hx hy => disjoint_left.mp h (mem_filter.mp hx).2 (mem_filter.mp hy).2
  rw [←card_union_of_disjoint hd,←filter_or]
  simp only [mem_union]

/-- Each cross term is a popcount on the suffix. The two terms are directed. -/
theorem edges_union {S T : Finset G} (h : Disjoint S T) (a : G) :
    edges a (S ∪ T) = edges a S + edges a T +
      (T ∩ S.image (· * a)).card + (T ∩ S.image (· * a⁻¹)).card := by
  have h₁ : (S.filter (fun x => x*a ∈ T)).image (· * a) = T ∩ S.image (· * a) := by
    ext x
    simp only [mem_inter,mem_image,mem_filter]
    constructor
    · rintro ⟨y,⟨hy,ht⟩,rfl⟩
      exact ⟨ht,y,hy,rfl⟩
    · rintro ⟨ht,y,hy,rfl⟩
      exact ⟨y,⟨hy,ht⟩,rfl⟩
  have h₂ : T.filter (fun x => x*a ∈ S) = T ∩ S.image (· * a⁻¹) := by
    ext x
    simp only [mem_inter,mem_image,mem_filter,mul_inv_eq_iff_eq_mul,exists_eq_right]
  unfold edges
  rw [filter_union,card_union_of_disjoint (h.mono (filter_subset _ _) (filter_subset _ _)),
    split_target h, split_target h,←h₁,←h₂, card_image_of_injective _ (mul_left_injective a)]
  omega
end A002956.Ratio
