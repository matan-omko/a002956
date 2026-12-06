import A002956.VerticalPopular
import A002956.VerticalGrow

namespace A002956.Vertical
open Finset
noncomputable section
variable {G α : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G] [DecidableEq α]
variable {Y : Finset α} {w : α → ℤ} {t : α → G} {D d : ℕ}

def Realized (Y : Finset α) (w : α → ℤ) (t : α → G) (H : AddSubgroup G)
    (m : ℕ) (V : Finset H) : Prop :=
  ∃ A ⊆ Y, ∃ B ⊆ Y, Disjoint A B ∧ A.card=m ∧ B.card=m ∧
    ∀ y∈V, ∃ W ⊆ A∪B, (∑ i ∈ W, w i) = ∑ i ∈ A, w i ∧
      (∑ i ∈ W, t i) = (∑ i ∈ A, t i) + (y:G)

omit [Fintype G] [DecidableEq G] in
theorem begin_pair (Y : Finset α) (w : α → ℤ) (t : α → G) (H : AddSubgroup G) :
    Realized Y w t H 0 {0} := by
  refine ⟨∅,empty_subset _,∅,empty_subset _,by simp,rfl,rfl,?_⟩
  intro y hy
  have he := mem_singleton.mp hy
  exact ⟨∅,empty_subset _,rfl,by simp [he]⟩

theorem take_pair {H : AddSubgroup G} {m : ℕ} {V : Finset H}
    (hi : Distinct Y w t) (v : Realized Y w t H m V) {x : H}
    (hx : (x:G)∈popular Y w t D) (xn : x≠0) (room : 2*D*(4*m)<Y.card) :
    Realized Y w t H (m+1) (larger V x) := by
  obtain ⟨A,hA,B,hB,dis,ha,hb,real⟩ := v
  have hc : 2*D*(2*(A∪B).card)<Y.card := by
    rw [card_union_of_disjoint dis,ha,hb,show 2*(m+m)=4*m by ring]
    exact room
  obtain ⟨i,hiy,j,hjy,hia,hja,hw,ht⟩ := free_pair hi _ hx hc
  have ne : i≠j := by
    intro h
    subst j
    apply xn
    exact Subtype.ext (by simpa using ht.symm)
  have h1 : i∉A := fun h => hia (mem_union_left _ h)
  have h2 : j∉B := fun h => hja (mem_union_right _ h)
  have hs : A∪B ⊆ insert i A∪insert j B :=
    union_subset_union (subset_insert _ _) (subset_insert _ _)
  refine ⟨insert i A,insert_subset hiy hA,insert j B,insert_subset hjy hB,?_,
    by rw [card_insert_of_not_mem h1,ha],by rw [card_insert_of_not_mem h2,hb],?_⟩
  · rw [disjoint_left]
    intro a ha' hb'
    rcases mem_insert.mp ha' with rfl|h
    · rcases mem_insert.mp hb' with e|e
      · exact ne e
      · exact hia (mem_union_right _ e)
    rcases mem_insert.mp hb' with rfl|e
    · exact hja (mem_union_left _ h)
    · exact disjoint_left.mp dis h e
  intro z hz
  rw [sum_insert h1,sum_insert h1]
  rcases mem_union.mp hz with hv|hv
  · obtain ⟨W,hW,hw',ht'⟩ := real z hv
    have h : i∉W := fun hi => hia (hW hi)
    refine ⟨insert i W,insert_subset (mem_union_left _ (mem_insert_self _ _)) (hW.trans hs),?_,?_⟩
    · rw [sum_insert h,hw']
    · rw [sum_insert h,ht',add_assoc]
  · obtain ⟨y,hy,rfl⟩ := mem_image.mp hv
    obtain ⟨W,hW,hw',ht'⟩ := real y hy
    have h : j∉W := fun hj => hja (hW hj)
    refine ⟨insert j W,insert_subset (mem_union_right _ (mem_insert_self _ _)) (hW.trans hs),?_,?_⟩
    · rw [sum_insert h,hw',hw]
    · rw [sum_insert h,ht',AddSubgroup.coe_add,← ht]
      abel

omit [Fintype G] [DecidableEq G] in
theorem generators (P : Finset G) (H : AddSubgroup G) (he : H=AddSubgroup.closure (P:Set G))
    (V : Finset H) (hv : ∀ y : H, y∈V ↔ (y:G)∈P) :
    ∀ y : H, y∈AddSubgroup.closure (V:Set H) := by
  let T := AddSubgroup.closure (V:Set H)
  have h : H ≤ T.map H.subtype := by
    conv_lhs => rw [he]
    apply (AddSubgroup.closure_le _).mpr
    intro x hx
    have hxH : x∈H := by rw [he]; exact AddSubgroup.subset_closure hx
    exact ⟨⟨x,hxH⟩,AddSubgroup.subset_closure ((hv _).mpr hx),rfl⟩
  intro y
  obtain ⟨z,hz,e⟩ := h y.property
  exact (show z=y from Subtype.ext e) ▸ hz

/-- A dense set of distinct points in a finite cylinder supplies a
vertical coset by disjoint switches. Every representation has the same
horizontal coordinate, and the two pools have equal size. -/
theorem vertical (hi : Distinct Y w t) (hp : 1≤D)
    (hd : Fintype.card G<2^d) (dense : Fintype.card G*(Y.image w).card ≤ D*Y.card)
    (room : 2*D*(4*(9*D*(2*d))) < Y.card) :
    ∃ H : AddSubgroup G, Fintype.card G ≤ 2*D*Nat.card H ∧
      ∃ A ⊆ Y, ∃ B ⊆ Y, Disjoint A B ∧ A.card = B.card ∧ A.card ≤ 9*D*(2*d) ∧
      ∀ y : G, y∈H → ∃ W ⊆ A∪B, (∑ i ∈ W, w i) = ∑ i ∈ A, w i ∧
        (∑ i ∈ W, t i) = (∑ i ∈ A, t i) + y := by
  classical
  let P := popular Y w t D
  let H := AddSubgroup.closure (P:Set G)
  let V : Finset H := univ.filter (fun y => (y:G)∈P)
  have hv (y : H) : y∈V ↔ (y:G)∈P := by simp [V]
  have he : V.image Subtype.val = P := by
    ext x
    constructor
    · intro hx
      obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
      exact (hv _).mp hy
    · intro hx
      let y : H := ⟨x,AddSubgroup.subset_closure hx⟩
      exact mem_image.mpr ⟨y,(hv _).mpr hx,rfl⟩
  have hc : V.card=P.card := by
    rw [←he,card_image_of_injective _ Subtype.val_injective]
  have hV : Fintype.card G ≤ 2*D*V.card := by
    rw [hc]
    exact popular_count hi (Nat.zero_lt_of_lt room) dense
  have ht : Fintype.card H ≤ Fintype.card G :=
    Fintype.card_le_of_injective Subtype.val Subtype.val_injective
  have hP : 0<V.card := Nat.pos_of_mul_pos_left (lt_of_lt_of_le Fintype.card_pos hV)
  have hl : Fintype.card H < 3*D*V.card := by
    have h := Nat.mul_pos hp hP
    linarith
  obtain ⟨m,hm,hm'⟩ := saturate V (generators P H rfl V hv) hl (ht.trans_lt hd)
    (Realized Y w t H) (begin_pair _ _ _ _) (by
      intro i hI B hB x hx hn
      apply take_pair hi hB ((hv _).mp hx) hn
      apply lt_of_le_of_lt _ room
      rw [show 3*(3*D)=9*D by ring] at hI
      gcongr)
  obtain ⟨A,hA,B,hB,dis,ha,hb,hW⟩ := hm'
  refine ⟨H,?_,A,hA,B,hB,dis,ha.trans hb.symm,?_,?_⟩
  · rw [Nat.card_eq_fintype_card]
    exact hV.trans (Nat.mul_le_mul_left _ (card_le_univ _))
  · rw [ha,show 9*D=3*(3*D) by ring]
    exact hm
  intro y hy
  exact hW ⟨y,hy⟩ (mem_univ _)

end
end A002956.Vertical
