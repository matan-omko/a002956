import A002956.Subgroups

namespace A002956.Descent
open Records Near Finset Fourier Sparse LiftedParts CoreTypes
noncomputable section
variable {n g q S m d : ℕ}

theorem cross {ι : Type*} (X : Finset ι) (w : ι → ℤ) {D R : ℤ}
    (hp : 0<D) (cap : ∀ i ∈ X, w i ≤ R+1) (tot : D≤∑ i ∈ X, w i) :
    ∃ Y ⊆ X, D≤∑ i ∈ Y, w i ∧ (∑ i ∈ Y, w i)≤D+R := by
  classical
  induction X using Finset.induction_on with
  | empty => simp at tot; omega
  | insert i X hi ih =>
    by_cases h : D≤∑ j ∈ X, w j
    · obtain ⟨Y,hy,hs⟩ := ih (fun j hj => cap j (mem_insert_of_mem hj)) h
      exact ⟨Y,hy.trans (subset_insert _ _),hs⟩
    · refine ⟨_,Subset.rfl,tot,?_⟩
      rw [sum_insert hi]
      have := cap i (mem_insert_self _ _)
      omega

/-- A strip of complete fibers among the subset sums of the reserved occurrences.
No compatibility with a chosen integer representative is needed on C. -/
def Strip (hd : q∣n) (a : Atom n) (C : Finset (Occ a)) (lo hi : ℕ) :=
  ∀ t : ℤ, lo≤t → t≤hi → ∀ x : ZMod n, proj hd x=(t:ZMod q) →
    ∃ T ⊆ C, (∑ i ∈ T, label a i)=x

theorem strip_screen {hd : q∣n} {a : Atom n} {C X : Finset (Occ a)} {lo hi : ℕ}
    (hp : 0<lo) (ht : hi<q) (band : Strip hd a C lo hi)
    (apart : Disjoint C X) (proper : C ∪ X ≠ univ)
    {U : Finset (Occ a)} (sub : U⊆X) {t : ℤ} (tl : lo≤t) (th : t≤hi)
    (eq : ((t+∑ i ∈ U, wt q a i : ℤ):ZMod q)=0) : False := by
  have pe : proj hd (-(∑ i ∈ U, label a i)) = (t:ZMod q) := by
    rw [map_neg,map_sum]
    rw [Int.cast_add,Int.cast_sum] at eq
    simp only [show ∀ i, proj hd (label a i) = (wt q a i:ZMod q) from label_proj hd a]
    exact (eq_neg_of_add_eq_zero_left eq).symm
  obtain ⟨T,tc,te⟩ := band t tl th _ pe
  have nz : (t:ZMod q)≠0 := by
    have ht0 : 0<t := by omega
    have htq : t.toNat < q := by omega
    rw [← Int.toNat_of_nonneg ht0.le, Int.cast_natCast,ne_eq,ZMod.natCast_zmod_eq_zero_iff_dvd]
    exact Nat.not_dvd_of_pos_of_lt (by omega) htq
  have e : (∑ i ∈ T ∪ U, label a i)=0 := by
    rw [sum_union ((apart.mono_left tc).mono_right sub),te,neg_add_cancel]
  rcases occurrence_minimal a _ e with em|full
  · have := (union_eq_empty.mp em).1
    rw [this,sum_empty] at te
    rw [← te,map_zero] at pe
    exact nz pe.symm
  · exact proper (Finset.Subset.antisymm (subset_univ _) (by rw [← full]; exact union_subset_union tc sub))

theorem strip_mass {hd : q∣n} {a : Atom n} {C X : Finset (Occ a)} {lo hi : ℕ}
    (hp : 0<lo) (ht : hi<q) (band : Strip hd a C lo hi)
    (apart : Disjoint C X) (proper : C ∪ X ≠ univ)
    (cap : ∀ i ∈ X, |wt q a i| ≤ (hi:ℤ)-lo+1)
    (U : Finset (Occ a)) (sub : U⊆X) :
    -(lo:ℤ)<∑ i ∈ U, wt q a i ∧ (∑ i ∈ U, wt q a i)<(q:ℤ)-hi := by
  constructor
  · by_contra! h
    obtain ⟨Y,hy,h1,h2⟩ := cross U (fun i => -wt q a i) (D:=lo) (R:=(hi:ℤ)-lo)
      (by omega) (fun i hi => (neg_le_abs _).trans (cap i (sub hi))) (by rw [sum_neg_distrib]; omega)
    apply strip_screen hp ht band apart proper (hy.trans sub) h1 (by omega)
    rw [sum_neg_distrib,neg_add_cancel,Int.cast_zero]
  · by_contra! h
    obtain ⟨Y,hy,h1,h2⟩ := cross U (wt q a) (D:=(q:ℤ)-hi) (R:=(hi:ℤ)-lo)
      (by omega) (fun i hi => (le_abs_self _).trans (cap i (sub hi))) h
    apply strip_screen hp ht band apart proper (hy.trans sub)
      (t:=(q:ℤ)-∑ i ∈ Y, wt q a i) (by omega) (by omega)
    rw [sub_add_cancel,Int.cast_natCast,ZMod.natCast_self]

theorem kernel_support (a : Atom n) (hn : n=g*q) (hg : 0<g) (hq : 0<q) :
    ((support a.val).filter (fun i => i.val%q=0)).card ≤
      supportLimit (rounds g) (Nat.sqrt g+1) := by
  obtain ⟨b,hb⟩ := inside a hn hg hq
  have tot := filter_card_add_filter_neg_card_eq_card (s:=support a.val) (fun i => i.val%q=0)
  have sb := support_bound hg b (rounds_ok g) (m:=Nat.sqrt g+1)
    (by simpa [sq] using (Nat.lt_succ_sqrt' g).le)
  unfold outside at hb
  change _ + (Finset.filter (fun i => i.val%q ≠ 0) (support a.val)).card = _ at tot
  omega

def labels {a : Atom n} (U : Finset (Occ a)) := U.image (fun i => i.1)

theorem negative_labels {a : Atom n} (hn : n=g*q) (hq : 0<q)
    (U : Finset (Occ a)) {lo B : ℕ} (hB : 0<B)
    (neg : ∀ i∈U, wt q a i < 0) (mass : -(lo:ℤ)<∑ i ∈ U, wt q a i) :
    (labels U).card ≤ (B-1)*g + lo/B := by
  let A := U.filter (fun i => -wt q a i < (B:ℤ))
  let D := U.filter (fun i => ¬ -wt q a i < (B:ℤ))
  have big : D.card ≤ lo/B := by
    apply (Nat.le_div_iff_mul_le hB).mpr
    have e : (D.card:ℤ)*B ≤ ∑ i ∈ U, -wt q a i := by
      calc
        _ = ∑ _i ∈ D, (B:ℤ) := by simp
        _ ≤ ∑ i ∈ D, -wt q a i := sum_le_sum (fun _ hi => le_of_not_gt (mem_filter.mp hi).2)
        _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun i h _ => by
          have := neg i h; omega)
    rw [sum_neg_distrib] at e
    exact_mod_cast (show (D.card:ℤ)*B ≤ lo by omega)
  let f (i : Fin n) : ℤ × Fin g :=
    (-rep q i.val,⟨i.val/q,(Nat.div_lt_iff_lt_mul hq).mpr (i.isLt.trans_eq hn)⟩)
  have hf : Function.Injective f := by
    intro i j he
    have hs : rep q i.val=rep q j.val := neg_injective (congrArg Prod.fst he)
    have ht : i.val/q=j.val/q := congrArg (fun z : ℤ × Fin g => z.2.val) he
    have heq : i.val%q=j.val%q := by
      rw [← ZMod.natCast_eq_natCast_iff',← rep_mod,← rep_mod,hs]
    apply Fin.ext
    rw [← Nat.mod_add_div i.val q,heq,ht,Nat.mod_add_div]
  have sm : (labels A).card ≤ (Icc (1:ℤ) (B-1) ×ˢ (univ : Finset (Fin g))).card := by
    apply card_le_card_of_injOn f _ hf.injOn
    intro i hi
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
    have ⟨h,h'⟩ := mem_filter.mp hj
    have hh := neg j h
    refine mem_product.mpr ⟨mem_Icc.mpr ?_,mem_univ _⟩
    change 1≤ -wt q a j ∧ -wt q a j ≤ (B:ℤ)-1
    omega
  rw [card_product,Int.card_Icc,card_univ,Fintype.card_fin,
    show ((B:ℤ)-1+1-1).toNat=B-1 by omega] at sm
  have sub : labels U ⊆ labels A ∪ labels D := by
    intro i hi
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
    by_cases h : -wt q a j < (B:ℤ)
    · exact mem_union_left _ (mem_image_of_mem _ (mem_filter.mpr ⟨hj,h⟩))
    · exact mem_union_right _ (mem_image_of_mem _ (mem_filter.mpr ⟨hj,h⟩))
  exact (card_le_card sub).trans ((card_union_le _ _).trans
    (Nat.add_le_add sm (card_image_le.trans big)))

end
end A002956.Descent
