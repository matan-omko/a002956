import A002956.VerticalCoset
import A002956.StabilizeStage
import A002956.PolarTransport
import A002956.ShapeNumerics

/-! # Popular pair sums in a cylinder

Ordered representation counts are twice their unordered counterparts.
A popular sum has a fresh representation after deletion of any sufficiently
small set of labels. In a box of width L and height h, at least half as
many sums as labels have this property.
-/
namespace A002956.PopularPairs
open Finset

variable {G : Type*} [AddCancelCommMonoid G] [DecidableEq G]

def sums (A : Finset G) : Finset G :=
  A.offDiag.image (fun p => p.1 + p.2)

def pairs (A : Finset G) (z : G) : Finset (G × G) :=
  A.offDiag.filter (fun p => p.1 + p.2 = z)

def popular (A : Finset G) (t : ℕ) : Finset G :=
  (sums A).filter (fun z => t < (pairs A z).card)

private theorem inj_left (A : Finset G) (z : G) : Set.InjOn (Prod.fst : G × G → G) (pairs A z : Set (G × G)) := by
  intro a ha b hb h
  have ha' := (mem_filter.mp ha).2
  have hb' := (mem_filter.mp hb).2
  exact Prod.ext h (add_left_cancel (by rw [h] at ha'; exact ha'.trans hb'.symm))

private theorem inj_right (A : Finset G) (z : G) : Set.InjOn (Prod.snd : G × G → G) (pairs A z : Set (G × G)) := by
  intro a ha b hb h
  have ha' := (mem_filter.mp ha).2
  have hb' := (mem_filter.mp hb).2
  exact Prod.ext (add_right_cancel (by rw [h] at ha'; exact ha'.trans hb'.symm)) h

/-- A pair with the prescribed sum survives any set of at most t/2 deletions. -/
theorem fresh {A : Finset G} {t : ℕ} {z : G} (hz : z ∈ popular A t)
    (spent : Finset G) (hspent : 2 * spent.card ≤ t) :
    ∃ x ∈ A, ∃ y ∈ A, x ≠ y ∧ x ∉ spent ∧ y ∉ spent ∧ x + y = z := by
  let S := pairs A z
  have hleft : (S.filter (fun p => p.1 ∈ spent)).card ≤ spent.card :=
    card_le_card_of_injOn Prod.fst (fun _ h => (mem_filter.mp h).2)
      ((inj_left A z).mono (by intro a ha; exact (mem_filter.mp ha).1))
  have hright : (S.filter (fun p => p.2 ∈ spent)).card ≤ spent.card :=
    card_le_card_of_injOn Prod.snd (fun _ h => (mem_filter.mp h).2)
      ((inj_right A z).mono (by intro a ha; exact (mem_filter.mp ha).1))
  by_contra hn
  have hsub : S ⊆ (S.filter (fun p => p.1 ∈ spent)) ∪ (S.filter (fun p => p.2 ∈ spent)) := by
    intro p hp
    obtain ⟨hmem,he⟩ := mem_filter.mp hp
    obtain ⟨hx,hy,hne⟩ := mem_offDiag.mp hmem
    by_cases h : p.1 ∈ spent
    · exact mem_union_left _ (mem_filter.mpr ⟨hp,h⟩)
    · have : p.2 ∈ spent := by
        by_contra hy'
        exact hn ⟨_, hx, _, hy, hne, h, hy', he⟩
      exact mem_union_right _ (mem_filter.mpr ⟨hp,this⟩)
  have hsum := (card_le_card hsub).trans ((card_union_le _ _).trans (Nat.add_le_add hleft hright))
  have hbig : t < S.card := (mem_filter.mp hz).2
  omega

theorem count (A : Finset G) (t : ℕ) :
    A.card * A.card - A.card ≤ (popular A t).card * A.card + (sums A).card * t := by
  let p := fun z => t < (pairs A z).card
  let f := fun z => (pairs A z).card
  have hsum : A.card * A.card - A.card = ∑ z ∈ sums A, f z := by
    rw [← offDiag_card]
    exact card_eq_sum_card_image (fun u : G × G => u.1 + u.2) A.offDiag
  rw [hsum, ← sum_filter_add_sum_filter_not (sums A) p f]
  apply Nat.add_le_add
  · rw [← smul_eq_mul]
    refine sum_le_card_nsmul _ _ _ fun z _ => ?_
    exact card_le_card_of_injOn Prod.fst
      (fun _ h => (mem_offDiag.mp (mem_filter.mp h).1).1) (inj_left A z)
  · apply le_trans _ (Nat.mul_le_mul_right t (card_filter_le (sums A) (fun z => ¬p z)))
    rw [← smul_eq_mul]
    exact sum_le_card_nsmul _ _ _ fun z h => le_of_not_gt (mem_filter.mp h).2

/-- A small sumset forces many sums with disjoint pairs of witnesses. -/
theorem many {A : Finset G} (hs : 4 ≤ A.card) {t : ℕ}
    (ht : 4 * (sums A).card * t ≤ A.card * A.card) :
    A.card ≤ 2 * (popular A t).card := by
  apply Nat.le_of_mul_le_mul_right _ (show 0 < A.card by omega)
  have h := count A t
  have h₄ := Nat.mul_le_mul_right A.card hs
  have h₁ : A.card ≤ A.card * A.card := by omega
  rw [Nat.sub_le_iff_le_add] at h
  nlinarith only [h, ht, h₄, h₁]

/-- In a box with L positive levels and h colors, at least |A|/2
sums survive deletion of any |A|²/(16 h L) labels. -/
theorem cylinder {h L : ℕ} [NeZero h] {A : Finset (ℤ × ZMod h)} (hs : 4 ≤ A.card)
    (hbox : ∀ x ∈ A, 1 ≤ x.1 ∧ x.1 ≤ (L : ℤ)) :
    ∃ P : Finset (ℤ × ZMod h), A.card ≤ 2 * P.card ∧
      ∀ z ∈ P, ∀ E : Finset (ℤ × ZMod h), 16 * h * L * E.card ≤ A.card * A.card →
        ∃ x ∈ A, ∃ y ∈ A, x ≠ y ∧ x ∉ E ∧ y ∉ E ∧ x + y = z := by
  have hh := NeZero.pos h
  have hl : 0 < L := by
    obtain ⟨x,hx⟩ := card_pos.mp (show 0 < A.card by omega)
    have := hbox x hx
    omega
  have hsum : (sums A).card ≤ 2 * h * L := by
    have sub : sums A ⊆ (Icc (1 : ℤ) (2 * L)) ×ˢ (univ : Finset (ZMod h)) := by
      intro z hz
      obtain ⟨⟨x,y⟩,hp,rfl⟩ := mem_image.mp hz
      obtain ⟨hx,hy,_⟩ := mem_offDiag.mp hp
      have hx' := hbox x hx
      have hy' := hbox y hy
      exact mem_product.mpr ⟨mem_Icc.mpr (show 1 ≤ x.1+y.1 ∧ x.1+y.1 ≤ 2*(L:ℤ) by omega),
        mem_univ _⟩
    apply (card_le_card sub).trans
    rw [card_product, card_univ, ZMod.card, Int.card_Icc,
      show (2 * (L:ℤ) + 1 - 1).toNat = 2 * L by omega]
    exact le_of_eq (by ring)
  let t := A.card * A.card / (8*h*L)
  have ht : 4 * (sums A).card * t ≤ A.card * A.card := by
    calc
      _ ≤ 4 * (2*h*L) * t := by gcongr
      _ = t * (8*h*L) := by ring
      _ ≤ _ := Nat.div_mul_le_self _ _
  refine ⟨popular A t, many hs ht, fun z hz E hE => fresh hz E ?_⟩
  apply (Nat.le_div_iff_mul_le (by positivity : 0 < 8*h*L)).mpr
  convert hE using 1
  ring

end A002956.PopularPairs
