import A002956.VerticalJump
namespace A002956.Vertical
open Finset
noncomputable section
variable {G α : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G] [DecidableEq α]

def paired (Y : Finset α) (w : α → ℤ) :=
  (Y ×ˢ Y).filter (fun p => w p.1=w p.2)

def matchesFor (Y : Finset α) (w : α → ℤ) (t : α → G) (x : G) :=
  (paired Y w).filter (fun p => t p.2-t p.1=x)

def popular (Y : Finset α) (w : α → ℤ) (t : α → G) (D : ℕ) :=
  univ.filter (fun x => Y.card ≤ 2*D*(matchesFor Y w t x).card)

omit [DecidableEq α] in
theorem energy (Y : Finset α) (w : α → ℤ) :
    Y.card^2 ≤ (Y.image w).card * (paired Y w).card := by
  let F (k : ℤ) := Y.filter (fun i => w i=k)
  have h1 : ∑ k ∈ Y.image w, (F k).card = Y.card := by
    unfold F
    rw [sum_card_fiberwise_eq_card_filter,filter_true_of_mem (fun i hi => mem_image_of_mem w hi)]
  have h2 : ∑ k ∈ Y.image w, (F k).card^2 = (paired Y w).card := by
    have hp (k : ℤ) : (F k).card^2 =
        ((paired Y w).filter (fun p => w p.1=k)).card := by
      rw [sq,← card_product]
      congr 1
      ext p
      simp only [F,paired,mem_product,mem_filter]
      constructor
      · rintro ⟨⟨a,b⟩,c,d⟩
        exact ⟨⟨⟨a,c⟩,b.trans d.symm⟩,b⟩
      · rintro ⟨⟨⟨a,c⟩,b⟩,d⟩
        exact ⟨⟨a,d⟩,c,b.symm.trans d⟩
    simp_rw [hp]
    rw [sum_card_fiberwise_eq_card_filter (paired Y w) (Y.image w) (fun p => w p.1)]
    have all (p : α × α) (h : p∈paired Y w) : w p.1∈Y.image w :=
      mem_image_of_mem w (mem_product.mp (mem_filter.mp h).1).1
    rw [filter_true_of_mem all]
  have h := sum_mul_sq_le_sq_mul_sq (Y.image w) (fun _ => (1:ℕ)) (fun k => (F k).card)
  simpa only [one_mul,h1,h2,one_pow,sum_const,smul_eq_mul,mul_one] using h

variable {Y : Finset α} {w : α → ℤ} {t : α → G} {D : ℕ}

def Distinct (Y : Finset α) (w : α → ℤ) (t : α → G) : Prop :=
  ∀ i ∈ Y, ∀ j ∈ Y, w i=w j → t i=t j → i=j

omit [Fintype G] [DecidableEq α] in
theorem match_spec {x : G} {p : α × α} (h : p∈matchesFor Y w t x) :
    (p.1∈Y ∧ p.2∈Y) ∧ w p.1=w p.2 ∧ t p.2-t p.1=x := by
  simpa only [matchesFor,paired,mem_filter,mem_product,and_assoc] using h

omit [Fintype G] [DecidableEq α] in
theorem first_inj (hi : Distinct Y w t) (x : G) :
    Set.InjOn Prod.fst (↑(matchesFor Y w t x) : Set (α × α)) := by
  rintro ⟨i,j⟩ ha ⟨k,l⟩ hb (e : i=k)
  subst k
  obtain ⟨⟨_,hj⟩,hw,ht⟩ := match_spec ha
  obtain ⟨⟨_,hl⟩,hw',ht'⟩ := match_spec hb
  exact Prod.ext rfl (hi j hj l hl (hw.symm.trans hw') (sub_left_inj.mp (ht.trans ht'.symm)))

omit [Fintype G] [DecidableEq α] in
theorem last_inj (hi : Distinct Y w t) (x : G) :
    Set.InjOn Prod.snd (↑(matchesFor Y w t x) : Set (α × α)) := by
  rintro ⟨i,j⟩ ha ⟨k,l⟩ hb (e : j=l)
  subst l
  obtain ⟨⟨hi',_⟩,hw,ht⟩ := match_spec ha
  obtain ⟨⟨hk,_⟩,hw',ht'⟩ := match_spec hb
  exact Prod.ext (hi i hi' k hk (hw.trans hw'.symm) (sub_right_inj.mp (ht.trans ht'.symm))) rfl

omit [DecidableEq α] in
theorem popular_count (hi : Distinct Y w t) (hy : 0<Y.card)
    (hd : Fintype.card G*(Y.image w).card ≤ D*Y.card) :
    Fintype.card G ≤ 2*D*(popular Y w t D).card := by
  have lower : Fintype.card G*Y.card ≤ D*(paired Y w).card := by
    apply Nat.le_of_mul_le_mul_right _ hy
    calc
      _ = Fintype.card G * Y.card^2 := by ring
      _ ≤ Fintype.card G * ((Y.image w).card * (paired Y w).card) :=
        Nat.mul_le_mul_left _ (energy Y w)
      _ ≤ _ := by linarith [Nat.mul_le_mul_right (paired Y w).card hd]
  let P := popular Y w t D
  have each (x : G) : 2*D*(matchesFor Y w t x).card ≤
      Y.card + (if x∈P then 2*D*Y.card else 0) := by
    by_cases h : x∈P
    · have hc : (matchesFor Y w t x).card ≤ Y.card :=
        card_le_card_of_injOn Prod.fst (fun _ hm => (match_spec hm).1.1) (first_inj hi x)
      rw [if_pos h]
      exact (Nat.mul_le_mul_left _ hc).trans (Nat.le_add_left _ _)
    · rw [if_neg h,add_zero]
      exact le_of_not_ge (fun e => h (mem_filter.mpr ⟨mem_univ _,e⟩))
  have ht : ∑ x : G, (matchesFor Y w t x).card = (paired Y w).card := by
    unfold matchesFor
    rw [sum_card_fiberwise_eq_card_filter]
    simp
  have hs := sum_le_sum (s:=univ) (fun x _ => each x)
  rw [← mul_sum,ht,sum_add_distrib,sum_const,card_univ,smul_eq_mul,← sum_filter,
    show (univ.filter (fun x => x∈P))=P by ext; simp,sum_const,smul_eq_mul] at hs
  apply Nat.le_of_mul_le_mul_right _ hy
  change _ ≤ 2*D*P.card*Y.card
  linarith

theorem free_pair (hi : Distinct Y w t) (U : Finset α) {x : G} (hm : x∈popular Y w t D)
    (room : 2*D*(2*U.card)<Y.card) :
    ∃ i ∈ Y, ∃ j ∈ Y, i∉U ∧ j∉U ∧ w i=w j ∧ t j-t i=x := by
  let T := matchesFor Y w t x
  let A := T.filter (fun p => p.1 ∈ U)
  let B := T.filter (fun p => p.2 ∈ U)
  have ha : A.card ≤ U.card := card_le_card_of_injOn Prod.fst
    (fun _ h => (mem_filter.mp h).2) ((first_inj hi x).mono (filter_subset _ _))
  have hb : B.card ≤ U.card := card_le_card_of_injOn Prod.snd
    (fun _ h => (mem_filter.mp h).2) ((last_inj hi x).mono (filter_subset _ _))
  have hm' : Y.card ≤ 2*D*T.card := (mem_filter.mp hm).2
  have ht : 2*U.card<T.card := Nat.lt_of_mul_lt_mul_left (room.trans_le hm')
  have small : (A∪B).card<T.card := by have := card_union_le A B; omega
  have hnot : ¬T ⊆ A∪B := fun sub => not_le_of_gt small (card_le_card sub)
  obtain ⟨p,hp,hp'⟩ := Finset.not_subset.mp hnot
  obtain ⟨⟨hx,hy⟩,hw,ht⟩ := match_spec hp
  exact ⟨p.1,hx,p.2,hy,fun h => hp' (mem_union_left _ (mem_filter.mpr ⟨hp,h⟩)),
    fun h => hp' (mem_union_right _ (mem_filter.mpr ⟨hp,h⟩)),hw,ht⟩

end
end A002956.Vertical
