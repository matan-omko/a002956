import A002956.ShapeHorizontal

namespace A002956.Shape
open Finset
noncomputable section
variable {α G : Type*} [DecidableEq α] [AddCommGroup G] [Fintype G] [DecidableEq G]
  {w : α → ℤ} {t : α → G} {Y A : Finset α} {L h B d J m : ℕ}

/-- Each weight and color has at most h preimages, including after
passing to a smaller set of available labels. -/
structure Box (w : α → ℤ) (t : α → G) (Y : Finset α) (L h : ℕ) : Prop where
  bounded : ∀ i∈Y, |w i|≤(L:ℤ)
  fibers : ∀ x : ℤ, ∀ y : G, (Y.filter (fun i => w i=x ∧ t i=y)).card ≤ h

omit [DecidableEq α] [AddCommGroup G] [Fintype G] in
theorem Box.mono (b : Box w t Y L h) (sub : A ⊆ Y) : Box w t A L h := by
  refine ⟨fun i hi => b.bounded i (sub hi),fun x y => ?_⟩
  exact (card_le_card (filter_subset_filter _ sub)).trans (b.fibers x y)

omit [DecidableEq α] in
theorem large_fiber {β : Type*} [DecidableEq β] {f : α → β} {T : Finset β}
    (map : ∀ i∈Y, f i∈T) (hc : m*T.card < Y.card) :
    ∃ b∈T, m<(Y.filter (fun i => f i=b)).card := by
  by_contra! h
  exact (not_le_of_gt hc) (card_le_mul_card_image_of_maps_to map m h)

omit [DecidableEq α] [AddCommGroup G] in
/-- A bin has matching colors and matching residues modulo the desired
step. The latter lets one use every new pair without any batching. -/
theorem bin_pair (b : Box w t Y L h) (hd : 0<d) (hb : 0<B) (hj : 0<J)
    (big : h*J*((2*L/B+1)*(Fintype.card G*d)) < Y.card) :
    ∃ i∈Y, ∃ j∈Y, ∃ r : ℕ, t i=t j ∧ w j=w i+(d:ℤ)*r ∧ J≤d*r ∧ d*r≤B := by
  let f (i : α) := ((w i+L)/(B:ℤ),t i,w i%(d:ℤ))
  let T := Icc (0:ℤ) ((2*L/B:ℕ):ℤ) ×ˢ (univ : Finset G) ×ˢ Ico (0:ℤ) d
  have hp : (0:ℤ)<B := by omega
  have dg : (0:ℤ)<d := by omega
  have map (i : α) (hi : i∈Y) : f i∈T := by
    have hx := abs_le.mp (b.bounded _ hi)
    refine mem_product.mpr ⟨mem_Icc.mpr ⟨Int.ediv_nonneg (by omega) hp.le,?_⟩,
      mem_product.mpr ⟨mem_univ _,mem_Ico.mpr ⟨Int.emod_nonneg _ dg.ne',Int.emod_lt_of_pos _ dg⟩⟩⟩
    dsimp only [f]
    rw [Int.natCast_ediv,Nat.cast_mul]
    apply Int.ediv_le_ediv hp
    omega
  have ht : T.card=(2*L/B+1)*(Fintype.card G*d) := by
    rw [show T=Icc (0:ℤ) ((2*L/B:ℕ):ℤ) ×ˢ (univ : Finset G) ×ˢ Ico (0:ℤ) d from rfl,
      card_product,card_product,card_univ,Int.card_Icc,Int.card_Ico]
    simp only [sub_zero,Int.toNat_natCast,← Int.natCast_succ]
  rw [← ht] at big
  obtain ⟨z,_,hz⟩ := large_fiber map big
  let U := Y.filter (fun i => f i=z)
  have hpU : U.Nonempty := card_pos.mp ((Nat.zero_le _).trans_lt hz)
  obtain ⟨i,hi,mi⟩ := exists_min_image U w hpU
  obtain ⟨j,hj',ma⟩ := exists_max_image U w hpU
  have he : f i=f j := (mem_filter.mp hi).2.trans (mem_filter.mp hj').2.symm
  obtain ⟨bin,co,mo⟩ : (w i+L)/(B:ℤ)=(w j+L)/(B:ℤ) ∧ t i=t j ∧ w i%(d:ℤ)=w j%(d:ℤ) := by
    simpa only [f,Prod.mk.injEq] using he
  have far : (J:ℤ)≤w j-w i := by
    apply le_of_not_gt; intro near
    have hc : U.card ≤ h*(Ico (w i) (w i+J)).card := by
      apply card_le_mul_card_image_of_maps_to (f:=w)
      · intro a ha
        exact mem_Ico.mpr ⟨mi a ha,by have := ma a ha; omega⟩
      intro x _
      apply le_trans _ (b.fibers x (t i))
      apply card_le_card
      intro a ha
      obtain ⟨ha,hx⟩ := mem_filter.mp ha
      obtain ⟨ha,hf⟩ := mem_filter.mp ha
      exact mem_filter.mpr ⟨ha,hx,congrArg (fun p : ℤ × G × ℤ => p.2.1)
        (hf.trans (mem_filter.mp hi).2.symm)⟩
    rw [Int.card_Ico,add_sub_cancel_left,Int.toNat_natCast] at hc
    exact (not_le_of_gt hz) hc
  have close : w j-w i≤(B:ℤ) := by
    have h1 := Int.emod_add_ediv (w i+L) (B:ℤ)
    have h2 := Int.emod_add_ediv (w j+L) (B:ℤ)
    rw [bin] at h1
    linarith [Int.emod_nonneg (w i+L) hp.ne',Int.emod_lt_of_pos (w j+L) hp]
  obtain ⟨r,hr⟩ := Int.ModEq.dvd (show w i≡w j [ZMOD (d:ℤ)] from mo)
  have rp : 0≤r := by
    apply le_of_not_gt; intro neg
    have hh := mul_neg_of_pos_of_neg dg neg
    omega
  refine ⟨i,(mem_filter.mp hi).1,j,(mem_filter.mp hj').1,r.toNat,co,?_,?_,?_⟩
  · rw [Int.toNat_of_nonneg rp]; linarith
  · apply Int.ofNat_le.mp
    rw [Nat.cast_mul,Int.toNat_of_nonneg rp,← hr]
    exact far
  · apply Int.ofNat_le.mp
    rw [Nat.cast_mul,Int.toNat_of_nonneg rp,← hr]
    exact close


theorem first_run (b : Box w t Y L h) (hb : 0<B) (hm : 0<m)
    (big : h*((2*L/B+1)*Fintype.card G)+B*(2*m) < Y.card) :
    ∃ A ⊆ Y, A.card≤2*m ∧ ∃ u z d, 0<d ∧ d≤B ∧ Run w t A u z d m := by
  by_contra hno
  have hits (d : ℕ) (hd : d ∈ Icc 1 B) :
      ∃ E : Finset α, E.card<2*m ∧
        ∀ i ∈ Y, ∀ j ∈ Y, t i=t j → w j=w i+(d:ℤ) → i∈E ∨ j∈E := by
    obtain ⟨hp,hs⟩ := mem_Icc.mp hd
    rcases hit_or_run w t Y d m hp hm with ⟨A,ha,hc,u,z,p⟩|he
    · exact (hno ⟨A,ha,hc,u,z,d,hp,hs,p⟩).elim
    exact he
  choose! E small hit using hits
  let T := (Icc 1 B).biUnion E
  have hc : T.card≤B*(2*m) := by
    simpa using card_biUnion_le_card_mul (Icc 1 B) E (2*m) (fun d hd => (small d hd).le)
  have hn : h*1*((2*L/B+1)*(Fintype.card G*1)) < (Y \ T).card := by
    simp only [mul_one]
    have hh := le_card_sdiff T Y
    omega
  obtain ⟨i,hi,j,hj,r,co,hw,hr,hb'⟩ :=
    bin_pair (b.mono sdiff_subset) (by decide : 0<1) hb (by decide : 0<1) hn
  simp only [one_mul,Nat.cast_one] at hw hr hb'
  have hm' : r∈Icc 1 B := mem_Icc.mpr ⟨hr,hb'⟩
  obtain ⟨iy,it⟩ := mem_sdiff.mp hi
  obtain ⟨jy,jt⟩ := mem_sdiff.mp hj
  exact (hit r hm' i iy j jy co hw).elim
    (fun h => it (mem_biUnion.mpr ⟨r,hm',h⟩)) (fun h => jt (mem_biUnion.mpr ⟨r,hm',h⟩))

/-- In each new bin match also modulo d. Every matched pair now extends
the old progression by itself, without discarding incomplete batches. -/
theorem enlarge {u : ℤ} {z : G} (b : Box w t Y L h) (hd : 0<d) (hb : 0<B)
    (hj : 0<J) (p : Run w t A u z d m) (sub : A ⊆ Y)
    (room : B ≤ d*(m+1)) (k : ℕ)
    (big : h*J*((2*L/B+1)*(Fintype.card G*d)) + A.card + 2*k < Y.card) :
    ∃ C ⊆ Y, C.card≤A.card+2*k ∧ ∃ v a l, Run w t C v a d l ∧ d*m+k*J ≤ d*l := by
  induction k generalizing A u z m with
  | zero => exact ⟨A,sub,by simp,u,z,m,p,by simp⟩
  | succ k ih =>
    have he : h*J*((2*L/B+1)*(Fintype.card G*d)) < (Y \ A).card := by
      have := le_card_sdiff A Y
      omega
    obtain ⟨i,hi,j,hj',r,ht,hw,h1,h2⟩ := bin_pair (b.mono sdiff_subset) hd hb hj he
    obtain ⟨iy,ia⟩ := mem_sdiff.mp hi
    obtain ⟨jy,ja⟩ := mem_sdiff.mp hj'
    let W := insert i (insert j A)
    have hs : W⊆Y := insert_subset iy (insert_subset jy sub)
    have hh : W.card ≤ A.card+2 := by
      unfold W
      have h3 := card_insert_le i (insert j A)
      have h4 := card_insert_le j A
      omega
    have hr := Nat.le_of_mul_le_mul_left (h2.trans room) hd
    have hl : B≤d*(m+r+1) := room.trans (Nat.mul_le_mul_left _ (by omega))
    obtain ⟨C,hc,small,v,a,l,pl,span⟩ :=
      ih (run_pair p ia ja ht hw hr) hs hl (by change _ + W.card + _ < _; omega)
    change C.card≤W.card+2*k at small
    refine ⟨C,hc,by omega,v,a,l,pl,?_⟩
    rw [Nat.mul_add] at span
    rw [Nat.succ_mul]
    omega

def Horizontal (α G : Type*) [AddCommGroup G] [Fintype G] [DecidableEq G] : Prop :=
  ∀ {w : α → ℤ} {t : α → G} {Y : Finset α} {L h B J M : ℕ},
    Box w t Y L h → (∀ i∈Y, w i≠0) →
    0<B → 0<J → Fintype.card G≤B →
    64*(h*Fintype.card G)*(2*L+1) ≤ B*Y.card →
    100*B^3*J ≤ M → 10*B*M ≤ Y.card → 10*B^2*(L+1)<M*J → B≤J →
    ∃ C⊆Y, C.card≤4*M ∧ ∃ u z d l, 0<d ∧ d≤B^2 ∧
      10*Fintype.card G*(L+1)<l ∧ Run w t C u z d l

end
end A002956.Shape
