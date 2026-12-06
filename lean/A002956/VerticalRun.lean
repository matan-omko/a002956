import A002956.VerticalCoset
import A002956.ShapeBins
import A002956.StabilizeLift
namespace A002956.Shape
open Finset
noncomputable section
variable {α G : Type*} [DecidableEq α] [AddCommGroup G] [Fintype G] [DecidableEq G]
  {w : α → ℤ} {t : α → G} {Y : Finset α} {B J M L D d : ℕ}

omit [DecidableEq α] [DecidableEq G] in
theorem quotient_box (H : AddSubgroup G) [DecidableEq (G ⧸ H)] (hi : Vertical.Distinct Y w t)
    (bd : ∀ i∈Y, |w i|≤(L:ℤ)) :
    Box w (fun i => QuotientAddGroup.mk' H (t i)) Y L (Nat.card H) := by
  refine ⟨bd,?_⟩
  intro x y
  let S := Y.filter (fun i => w i=x ∧ QuotientAddGroup.mk' H (t i)=y)
  obtain ⟨z,hz⟩ := QuotientAddGroup.mk'_surjective H y
  have he (i : ↥S) : t i.val-z∈H := by
    apply (QuotientAddGroup.eq_zero_iff _).mp
    change QuotientAddGroup.mk' H _ = 0
    rw [map_sub,(mem_filter.mp i.property).2.2,hz,sub_self]
  let f (i : ↥S) : H := ⟨t i.val-z,he i⟩
  have hin : Function.Injective f := by
    intro i j h
    have hi' := mem_filter.mp i.property
    have hj' := mem_filter.mp j.property
    apply Subtype.ext
    exact hi _ hi'.1 _ hj'.1 (hi'.2.1.trans hj'.2.1.symm)
      (sub_left_inj.mp (congrArg Subtype.val h))
  have hh := Nat.card_le_card_of_injective f hin
  rw [Nat.card_eq_fintype_card (α:=↥S),Fintype.card_coe] at hh
  exact hh

omit [DecidableEq α] in
theorem weight_count (bd : ∀ i∈Y, |w i|≤(L:ℤ)) :
    (Y.image w).card ≤ 2*L+1 := by
  have hs : Y.image w ⊆ Icc (-(L:ℤ)) L := by
    intro j hj
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hj
    exact mem_Icc.mpr (abs_le.mp (bd _ hi))
  apply (card_le_card hs).trans
  rw [Int.card_Icc]
  omega

theorem initialRun
    (hor : ∀ H : AddSubgroup G, ∀ [Fintype (G ⧸ H)] [DecidableEq (G ⧸ H)],
      Horizontal α (G ⧸ H))
    (hi : Vertical.Distinct Y w t) (bd : ∀ i∈Y, |w i| ≤ (L:ℤ))
    (nz : ∀ i∈Y, w i≠0) (hp : 1≤D) (hd : Fintype.card G<2^d)
    (dense : Fintype.card G*(2*L+1) ≤ D*Y.card)
    (room : 2*D*(4*(9*D*(2*d))) < Y.card)
    (hB : 128*D ≤ B) (hJ : 0<J) (hM : 100*B^3*J ≤ M)
    (hY : 20*B*M ≤ Y.card) (hL : 10*B^2*(L+1)<M*J)
    (hC : 2*(9*D*(2*d)) ≤ M) (hBJ : B≤J) :
    ∃ (H : AddSubgroup G) (A : Finset α) (u : ℤ) (z : G) (d m : ℕ),
      A ⊆ Y ∧ A.card+d*H.index ≤ 6*M ∧ d*H.index ≤ B^3 ∧
      0<d ∧ 10*H.index*(L+1)<m ∧ FullRun w t H A u z d m := by
  classical
  obtain ⟨H,hH,A,hA,C,hc,dis,eq,hsize,vert⟩ := Vertical.vertical hi hp hd
    ((Nat.mul_le_mul_left _ (weight_count bd)).trans dense) room
  letI : Fintype (G ⧸ H) := Fintype.ofFinite _
  have hidx : H.index = Fintype.card (G ⧸ H) := H.index_eq_card.trans Nat.card_eq_fintype_card
  have heq : Nat.card H * Fintype.card (G ⧸ H)=Fintype.card G := by
    rw [←hidx,H.card_mul_index,Nat.card_eq_fintype_card]
  have hiH : H.index≤B := by
    apply Nat.le_of_mul_le_mul_right _ (Nat.card_pos (α:=H))
    rw [H.index_mul_card,Nat.card_eq_fintype_card]
    exact hH.trans (Nat.mul_le_mul_right _ (by omega))
  have hpB : 0<B := by omega
  let E := A ∪ C
  let F := Y \ E
  have es : E⊆Y := union_subset hA hc
  have em : E.card ≤ M := by unfold E; rw [card_union_of_disjoint dis]; omega
  have cf : F.card = Y.card - E.card := card_sdiff es
  have hm' : M ≤ B*M := Nat.le_mul_of_pos_left M hpB
  have hm2 : 20*(B*M) ≤ Y.card := by linarith
  have hs : 10*B*M ≤ F.card := by rw [mul_assoc]; omega
  have hhalf : Y.card ≤ 2*F.card := by omega
  have hdense : 64*(Nat.card H*Fintype.card (G ⧸ H))*(2*L+1) ≤ B*F.card := by
    rw [heq]
    linarith [Nat.mul_le_mul_left D hhalf,Nat.mul_le_mul_right F.card hB]
  obtain ⟨X,hX,hx,u,z,e,l,pe,he,span,run⟩ :=
    hor H ((quotient_box H hi bd).mono (show F⊆Y from sdiff_subset))
      (fun i hi => nz i (mem_sdiff.mp hi).1) hpB hJ (hidx ▸ hiH) hdense hM hs hL hBJ
  have apart : Disjoint X E := disjoint_left.mpr fun _ hx => (mem_sdiff.mp (hX hx)).2
  obtain ⟨y,p⟩ := lift_run run vert apart
  have idx : e*H.index ≤ B^3 := by
    apply (Nat.mul_le_mul he hiH).trans_eq
    ring
  have bm : B^3 ≤ M := by
    apply le_trans _ hM
    exact (Nat.le_mul_of_pos_left _ (show 0<100 by decide)).trans (Nat.le_mul_of_pos_right _ hJ)
  rw [←hidx] at span
  refine ⟨H,X∪E,u+∑ i∈A, w i,y,e,l,union_subset (hX.trans sdiff_subset) es,?_,idx,pe,span,p⟩
  rw [card_union_of_disjoint apart]
  omega

end
end A002956.Shape
