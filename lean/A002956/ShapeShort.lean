import A002956.ShapeBins

namespace A002956.Shape
open Finset
noncomputable section
variable {α G : Type*} [AddCommGroup G] [Fintype G]
  {w : α → ℤ} {t : α → G} {Y A : Finset α} {L h B J m M : ℕ}

/-- Groups of |G| equal points give a progression with color zero.
For negative weights the progression is read in reverse order. -/
theorem equal_points {x : ℤ} {y : G} (h : ∀i∈A, w i=x ∧ t i=y)
    (large : Fintype.card G*(m+1) ≤ A.card) :
    ∃ u, Run w t A u 0 (Fintype.card G*x.natAbs) m := by
  classical
  let p := Fintype.card G
  have hp : 0<p := Fintype.card_pos
  have get (r : ℕ) (hr : 0<r) (hr' : r≤m+1) :
      ∃ U⊆A, U.Nonempty ∧ (∑ i∈U,w i)=(p:ℤ)*r*x ∧ (∑ i∈U,t i)=0 := by
    obtain ⟨U,hu,hc⟩ := exists_subset_card_eq ((Nat.mul_le_mul_left p hr').trans large)
    refine ⟨U,hu,card_pos.mp (by rw [hc]; exact Nat.mul_pos hp hr),?_,?_⟩
    · rw [sum_congr rfl (g:=fun _ => x) (fun i hi => (h i (hu hi)).1),sum_const,hc,
        nsmul_eq_mul,Nat.cast_mul]
    · rw [sum_congr rfl (g:=fun _ => y) (fun i hi => (h i (hu hi)).2),sum_const,hc,mul_nsmul]
      simp [p]
  by_cases hx : 0≤x
  · refine ⟨(p:ℤ)*x,?_⟩
    intro k hk
    obtain ⟨U,hu,ne,hw,ht⟩ := get (k+1) (by omega) (by omega)
    refine ⟨U,hu,ne,?_,ht⟩
    rw [hw,Nat.cast_mul,Int.natCast_natAbs,abs_of_nonneg hx]
    push_cast
    dsimp [p]
    ring
  · refine ⟨(p:ℤ)*((m:ℤ)+1)*x,?_⟩
    intro k hk
    obtain ⟨U,hu,ne,hw,ht⟩ := get (m+1-k) (by omega) (by omega)
    refine ⟨U,hu,ne,?_,ht⟩
    rw [hw,Nat.cast_mul,Int.natCast_natAbs,abs_of_neg (lt_of_not_ge hx),Nat.cast_sub (by omega)]
    push_cast
    dsimp [p]
    ring

variable [DecidableEq G]

theorem short_run (b : Box w t Y L h) (nz : ∀i∈Y, w i≠0)
    (hb : 0<B) (hp : Fintype.card G≤B) (big : 100*B^3*J≤M)
    (size : 10*B*M≤Y.card) (bj : B≤J) (hs : 2*L+1<B) :
    ∃ C⊆Y, C.card≤4*M ∧ ∃ u z d l, 0<d ∧ d≤B^2 ∧
      10*Fintype.card G*(L+1)<l ∧ Run w t C u z d l := by
  let p := Fintype.card G
  let l := 10*p*(L+1)+1
  have pp : 0<p := Fintype.card_pos
  have bp : 1≤B^2 := Nat.pow_pos hb
  have bp' : 1≤B^3 := Nat.pow_pos hb
  have pb : p≤B := hp
  have hl : l+1 ≤ 12*B^2 := by
    have hh : 10*p*(L+1) ≤ 10*B*B := by gcongr; omega
    unfold l
    linarith
  have ha : p*(l+1)≤12*B^3 :=
    (Nat.mul_le_mul pb hl).trans_eq (by ring)
  have hM : 100*B^3 ≤ M :=
    (Nat.le_mul_of_pos_right _ (show 0<J by omega)).trans big
  let T := Icc (-(L:ℤ)) (L:ℤ) ×ˢ (univ : Finset G)
  let f (i : α) := (w i,t i)
  have map : ∀ i∈Y, f i∈T := fun i hi =>
    mem_product.mpr ⟨mem_Icc.mpr (abs_le.mp (b.bounded i hi)),mem_univ _⟩
  have tc : T.card ≤ B*B := by
    unfold T
    rw [card_product,card_univ,Int.card_Icc]
    exact Nat.mul_le_mul (by omega) hp
  have hsize : p*(l+1)*T.card<Y.card := by
    apply lt_of_lt_of_le _ size
    apply lt_of_le_of_lt (Nat.mul_le_mul ha tc)
    have he := Nat.mul_le_mul_left (10*B) ((Nat.mul_le_mul_left (100*B^3) bj).trans big)
    have h5 : 0<B^5 := Nat.pow_pos hb
    linarith
  obtain ⟨⟨x,y⟩,_,he⟩ := large_fiber map hsize
  obtain ⟨C,hc,hcard⟩ := exists_subset_card_eq he.le
  have cy : C⊆Y := hc.trans (filter_subset _ _)
  have same (i : α) (hi : i∈C) : w i=x ∧ t i=y := Prod.mk.inj (mem_filter.mp (hc hi)).2
  obtain ⟨u,hr⟩ := equal_points (m:=l) same hcard.ge
  obtain ⟨i,hi⟩ := card_pos.mp (show 0<C.card by rw [hcard]; positivity)
  have x0 : x≠0 := (same i hi).1 ▸ nz i (cy hi)
  have xb := b.bounded i (cy hi)
  rw [(same i hi).1,← Int.natCast_natAbs] at xb
  refine ⟨C,cy,by omega,u,0,p*x.natAbs,l,Nat.mul_pos pp (Int.natAbs_pos.mpr x0),?_,?_,hr⟩
  · rw [sq]
    exact Nat.mul_le_mul pb (by omega)
  · exact Nat.lt_succ_self _

end
end A002956.Shape
