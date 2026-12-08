import WrappedSums

/-! # A single quotient produces a stable band

In the finite cylinder quotient, the growth step realizes every required
residue with few labels. Append disjoint pairs summing to the wrapping
period and lift the representatives to a strip. -/

namespace A002956.PopularPairs
open Finset Shape
variable {α : Type*} [DecidableEq α] {h : ℕ} [NeZero h]
variable {Y : Finset α} {L k d : ℕ}

/-- The number of copies needed to lift all levels of the strip. -/
def copies (k d : ℕ) := (2 * spend k d + 2*k + 8) * k

/-- Total number of spent labels including the representatives. -/
def cost (k d : ℕ) := spend k d + 2 * copies k d

private theorem multiples {G : Type*} [AddCommGroup G] {f : α → G} {w : G}
    (E : Finset α) (j : ℕ)
    (fresh : ∀ F : Finset α, F.card < E.card+2*j →
      ∃ x ∈ Y, ∃ y ∈ Y, x ≠ y ∧ x ∉ F ∧ y ∉ F ∧ f x + f y = w) :
    ∃ D ⊆ Y, Disjoint E D ∧ D.card = 2*j ∧
      ∀ i : ℕ, i ≤ j → ∃ T ⊆ D, ∑ x ∈ T, f x = i • w := by
  induction j with
  | zero =>
    refine ⟨∅,empty_subset _, by simp,by simp,?_⟩
    intro i hi
    exact ⟨∅,empty_subset _,by simp [show i = 0 by omega]⟩
  | succ j ih =>
    obtain ⟨D,hD,dis,hc,rep⟩ := ih (fun F hf => fresh F (by omega))
    obtain ⟨x,hx,y,hy,hne,hx',hy',he⟩ := fresh (E ∪ D)
      (by rw [card_union_of_disjoint dis,hc]; omega)
    simp only [mem_union,not_or] at hx' hy'
    have hh : x ∉ insert y D := by simp [hne,hx'.2]
    refine ⟨insert x (insert y D),insert_subset hx (insert_subset hy hD),?_,?_,?_⟩
    · simp only [disjoint_insert_right,hx'.1,hy'.1,dis,not_false_eq_true,and_self]
    · rw [card_insert_of_not_mem hh,card_insert_of_not_mem hy'.2,hc];omega
    intro i hi
    rcases hi.eq_or_lt with rfl|hlt
    · obtain ⟨T,hT,et⟩ := rep j le_rfl
      have hyT := insert_subset_insert y hT
      refine ⟨insert x (insert y T),insert_subset_insert x hyT,?_⟩
      rw [sum_insert (fun h => hh (hyT h)),sum_insert (fun h => hy'.2 (hT h)),
        et,← add_assoc,he,add_comm,add_smul,one_smul]
    · obtain ⟨T,hT,et⟩ := rep i (by omega)
      exact ⟨T,hT.trans ((subset_insert _ _).trans (subset_insert _ _)),et⟩

private theorem band_size {k d L : ℕ} (hk : 0 < k) (hl : 0 < L) :
    let lo := (spend k d+1)*L
    let hi := (spend k d+2*k+7)*L
    2*(L+1)+2*k < hi-lo ∧ lo ≤ cost k d*L ∧ hi ≤ cost k d*L := by
  intro lo hi
  have hc : spend k d+2*k+7 ≤ cost k d := by
    have big := Nat.le_mul_of_pos_right (2*spend k d+2*k+8) hk
    unfold cost copies
    omega
  have maxhi : hi ≤ cost k d*L := Nat.mul_le_mul_right _ hc
  have maxlo : lo ≤ cost k d*L := Nat.mul_le_mul_right _ (by omega)
  refine ⟨?_,maxlo,maxhi⟩
  unfold lo hi
  rw [← Nat.sub_mul]
  have he : spend k d+2*k+7-(spend k d+1) = 2*k+6 := by omega
  rw [he]
  nlinarith

/-- A single application of the fresh-pair construction gives a
positive strip for a positive part A of the available labels Y. -/
theorem positive_band {u : α → ℤ} {v : α → ZMod h} {A : Finset α}
    (sub : A ⊆ Y) (inj : Set.InjOn (fun i => (u i,v i)) (A : Set α))
    (pos : ∀ i ∈ A, 0 < u i) (hb : ∀ i ∈ Y, |u i| ≤ (L:ℤ))
    (hs : 4 ≤ A.card) (dense : 4*h*L < k*A.card) (small : 2*h*L < 2^d)
    (room : 16*h*L*cost k d ≤ A.card*A.card) :
    StableBand u v Y L (cost k d) k 1 := by
  classical
  let f (i : α) := (u i,v i)
  have ha : (A.image f).card = A.card := card_image_iff.mpr inj
  have hk : 0 < k := Nat.pos_of_mul_pos_right (Nat.zero_lt_of_lt dense)
  have hl : 0 < L := by
    obtain ⟨i,hi⟩ := card_pos.mp (by omega : 0 < A.card)
    have := pos i hi
    have := (abs_le.mp (hb i (sub hi))).2
    omega
  obtain ⟨P,w,hw,hw0,hw1,hP,hin,fr⟩ := popular_wrap (h:=h) (L:=L)
    (A:=A.image f) (by omega) (by
      intro z hz
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hz
      exact ⟨pos i hi,(abs_le.mp (hb i (sub hi))).2⟩)
  let Q := (Cylinder h ⧸ AddSubgroup.zmultiples w)
  let π := wrap w
  have hc : Nat.card Q = w.1.toNat * h := wrap_card hw0
  letI : Finite Q := Nat.finite_of_card_ne_zero (by rw [hc]; have := NeZero.pos h; exact
    (Nat.mul_pos (by omega) this).ne')
  letI : Fintype Q := Fintype.ofFinite Q
  have hp : (P.image π).card = P.card := card_image_iff.mpr hin
  have upper : Nat.card Q ≤ 2*h*L := by
    rw [hc,mul_right_comm 2]
    exact Nat.mul_le_mul_right _ (by omega)
  have den : Nat.card Q < k*(P.image π).card := by
    rw [hp]
    rw [ha] at hP
    have hi := Nat.mul_le_mul_left k hP
    rw [mul_assoc 4] at dense
    rw [mul_assoc 2] at upper
    rw [mul_left_comm k 2] at hi
    omega
  have lower : L ≤ k*w.1.toNat := by
    have hi := card_le_univ (P.image π)
    rw [← Nat.card_eq_fintype_card,hc,hp] at hi
    have hg := Nat.mul_le_mul_left k (hP.trans (Nat.mul_le_mul_left _ hi))
    rw [ha,mul_left_comm k 2,← mul_assoc k] at hg
    apply Nat.le_of_mul_le_mul_right _ (NeZero.pos h)
    rw [mul_assoc 4 h L,mul_comm h L] at dense
    omega
  have fresh (z : Cylinder h) (hz : z∈P) (E : Finset α) (hc : E.card ≤ cost k d) :
      ∃ i ∈ Y, ∃ j ∈ Y, i ≠ j ∧ i ∉ E ∧ j ∉ E ∧ f i + f j = z := by
    obtain ⟨x,hx,y,hy,hn,hx',hy',he⟩ := fr z hz (E.image f) (by
      rw [ha]
      exact (Nat.mul_le_mul_left _ (card_image_le.trans hc)).trans room)
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hy
    exact ⟨i,sub hi,j,sub hj,fun e => hn (congrArg f e),fun e => hx' (mem_image_of_mem f e),
      fun e => hy' (mem_image_of_mem f e),he⟩
  obtain ⟨E,hE,ec,K,kp,ks,rest,rep⟩ := representatives (Y:=Y) (fun i => π (f i))
    (P.image π) den (upper.trans_lt small) (by
      intro z hz T ht
      obtain ⟨p,hp,rfl⟩ := mem_image.mp hz
      obtain ⟨i,hi,j,hj,ij,fi,fj,eq⟩ := fresh p hp T (by unfold cost spend;omega)
      exact ⟨i,hi,j,hj,ij,fi,fj,by rw [← map_add,eq]⟩)
  let Γ := K.comap π
  have idx : Γ.index = K.index :=
    K.index_comap_of_surjective (QuotientAddGroup.mk'_surjective _)
  obtain ⟨D,hD,dis,dc,run⟩ := multiples (f:=f) (Y:=Y) (w:=w) E (copies k d)
    (fun F hF => fresh w hw F (by unfold cost;omega))
  let C := E ∪ D
  have cY : C ⊆ Y := union_subset hE hD
  have cc : C.card ≤ cost k d := by
    unfold C cost
    rw [card_union_of_disjoint dis,dc]
    omega
  let lo := (spend k d + 1)*L
  let hi := (spend k d + 2*k + 7)*L
  have ⟨width,clo,chi⟩ := band_size (d:=d) hk hl
  have wide : 2*(L+1)+2*k < hi-lo := width
  have wide' : (2:ℤ)*(L+1)+2*Γ.index < (hi:ℤ)-lo := by omega
  refine ⟨Γ,C,Y \ C,lo,hi,Γ.index,by omega,by omega,by omega,?_,cY,cc,Subset.rfl,?_,?_,
    wide',?_,?_,?_⟩
  · simpa using Γ.nsmul_index_mem ((1:ℤ),(0:ZMod h))
  · have hh : Y \ (Y \ C) ⊆ C := fun _ hi => by simp only [mem_sdiff] at *;tauto
    simpa using (card_le_card hh).trans cc
  · intro i hi
    apply AddSubgroup.mem_comap.mpr
    obtain ⟨hiy,hic⟩ := mem_sdiff.mp hi
    exact rest i (mem_sdiff.mpr ⟨hiy,fun h => hic (mem_union_left _ h)⟩)
  · intro z hz hz' r hr
    let R : Set (Cylinder h) := {x | ∃ V ⊆ E, ∑ i ∈ V, f i = x}
    have reps : ∀ y ∈ (Γ:Set (Cylinder h)), ∃ x ∈ R, π y = π x ∧
        |x.1| ≤ ((spend k d*L:ℕ):ℤ) := by
      intro y hy
      obtain ⟨V,hV,hv⟩ := rep (π y) hy
      refine ⟨∑ i ∈ V, f i,⟨V,hV,rfl⟩,by rw [map_sum,hv],?_⟩
      unfold f
      rw [sum_point]
      apply (bounded_coord u V L (fun i hi => hb i (hE (hV hi)))).trans
      exact_mod_cast Nat.mul_le_mul_right _ ((card_le_card hV).trans ec)
    have bottom : ((spend k d*L:ℕ):ℤ) ≤ z := by
      exact le_trans (by exact_mod_cast Nat.mul_le_mul_right L (Nat.le_add_right (spend k d) 1)) hz
    have top : z ≤ (copies k d:ℤ)*w.1-((spend k d*L:ℕ):ℤ) := by
      have hh : hi + spend k d * L ≤ copies k d * w.1.toNat := by
        unfold hi copies
        calc
          _ = (2*spend k d+2*k+7)*L := by ring
          _ ≤ (2*spend k d+2*k+8)*(k*w.1.toNat) := by gcongr;omega
          _ = _ := by ring
      have hx : (hi:ℤ)+((spend k d*L:ℕ):ℤ) ≤ (copies k d:ℤ)*(w.1.toNat:ℤ) := by
        exact_mod_cast hh
      rw [Int.toNat_of_nonneg hw0.le] at hx
      omega
    obtain ⟨x,⟨V,hV,rfl⟩,i,hi',eq⟩ := lift_strip (Γ:=(Γ:Set (Cylinder h))) hw0 reps
      (y:=(z,r)) hr bottom top
    obtain ⟨T,hT,ht⟩ := run i hi'
    have he : (∑ j ∈ V ∪ T, f j) = (z,r) := by rw [sum_union (Disjoint.mono hV hT dis),ht,←eq]
    have hn : (V ∪ T).Nonempty := by
      apply nonempty_iff_ne_empty.mpr
      intro e
      rw [e,sum_empty] at he
      have he' := congrArg Prod.fst he
      have hp : 0 < lo := by unfold lo; positivity
      change (0:ℤ) = z at he'
      omega
    unfold f at he
    rw [sum_point] at he
    exact ⟨V ∪ T,union_subset_union hV hT,hn,(Prod.mk.inj he).1,(Prod.mk.inj he).2⟩
  · rw [abs_of_nonneg (by positivity : 0 ≤ (lo:ℤ))]
    exact_mod_cast clo
  · rw [abs_of_nonneg (by positivity : 0 ≤ (hi:ℤ))]
    exact_mod_cast chi

end A002956.PopularPairs
