import A002956.ShapeSets

namespace A002956.Shape
open Records Near Descent Finset Filter Asymptotics
noncomputable section
variable {n : ℕ} [NeZero n]

/-- A finite geometric assertion on a set of distinct nonkernel residues.
The choice of a Fourier direction, all multiplicities, the kernel,
the sparse case and the subgroup alternative have been taken out. -/
def Geometry (n : ℕ) [NeZero n] : Prop :=
  ∀ q : ℕ, 1<q → q∣n → narrow n≤rounds n*q → ∀ Y : Finset (Fin n),
    Free Y → SieveRates.scrap n<2*Y.card →
    (∀ i ∈ Y, i.val%q≠0 ∧ (narrow n:ℤ)*|rep q i.val|≤(rounds n:ℤ)*q) →
    (∀ Q : ℕ, 1<Q → Q∣n → SieveRates.cutoff n < (Y.filter (fun i => i.val%Q≠0)).card) →
    ∃ (g : n.divisors) (u : (ZMod n)ˣ) (C : Finset (Fin n)) (lo hi : ℕ),
      C ⊆ Y.image (eunit u) ∧ 0<lo ∧ lo≤hi ∧ hi<n/g.val ∧
      lo*g.val≤(SieveRates.cutoff n)^2 ∧ Covers (full_div g) C lo hi ∧
      2*(C ∪ ((Y.image (eunit u)).filter (fun i => (hi:ℤ)-lo+1 < |rep (n/g.val) i.val|))).card
        ≤ SieveRates.cutoff n

theorem transfer {a : Atom n} {Y C : Finset (Fin n)} {q lo hi m : ℕ}
    {u : (ZMod n)ˣ} (hy : Y ⊆ Sparse.support a.val)
    (few : 2*((Sparse.support a.val) \ Y).card < m)
    (small : 2*(C ∪ ((Y.image (eunit u)).filter
      (fun i => (hi:ℤ)-lo+1 < |rep q i.val|))).card ≤ m)
    (hc : C ⊆ Y.image (eunit u)) :
    C ⊆ Sparse.support (orient u a).val ∧ (C ∪ far q (orient u a) lo hi).card < m := by
  have eq : Sparse.support (orient u a).val = (Sparse.support a.val).image (eunit u) := by
    ext i
    obtain ⟨j,rfl⟩ := (eunit u).surjective i
    simp [Sparse.support,orient_pull,(eunit u).injective.eq_iff]
  refine ⟨hc.trans ((image_subset_image hy).trans eq.ge),?_⟩
  let V := (Y.image (eunit u)).filter (fun i => (hi:ℤ)-lo+1 < |rep q i.val|)
  let W := ((Sparse.support a.val) \ Y).image (eunit u)
  have sub : C ∪ far q (orient u a) lo hi ⊆ (C ∪ V) ∪ W := by
    intro i h
    rcases mem_union.mp h with h|h
    · exact mem_union_left _ (mem_union_left _ h)
    obtain ⟨ha,hb⟩ := mem_filter.mp h
    rw [eq] at ha
    obtain ⟨j,hj,rfl⟩ := mem_image.mp ha
    by_cases hY : j∈Y
    · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨mem_image_of_mem _ hY,hb⟩))
    · exact mem_union_right _ (mem_image_of_mem _ (mem_sdiff.mpr ⟨hj,hY⟩))
  have hw : W.card ≤ ((Sparse.support a.val) \ Y).card := card_image_le
  have hsum := (card_le_card sub).trans (card_union_le _ _)
  change 2*(C ∪ V).card≤m at small
  omega

theorem escaped {a : Atom n} {u : (ZMod n)ˣ} {Y : Finset (Fin n)}
    (h : Ready n)
    (high : ¬SubgroupCase (budgetLabels (SieveRates.cutoff n) (rounds n)) a)
    (few : 2*((Sparse.support (orient u a).val) \ Y).card < SieveRates.cutoff n)
    (Q : ℕ) (hq : 1<Q) (hd : Q∣n) :
    SieveRates.cutoff n < (Y.filter (fun i => i.val%Q≠0)).card := by
  by_contra! hsmall
  let g : n.divisors := ⟨n/Q,Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd hd,NeZero.ne n⟩⟩
  apply high
  refine ⟨g,u,?_⟩
  rw [show n/g.val=Q from Nat.div_div_self hd (NeZero.ne n)]
  refine ⟨hq,?_⟩
  have hsub : outside Q (orient u a) ⊆
      (Y.filter (fun i => i.val%Q≠0)) ∪ (Sparse.support (orient u a).val \ Y) := by
    intro i hi
    obtain ⟨ha,hb⟩ := mem_filter.mp hi
    by_cases he : i∈Y
    · exact mem_union_left _ (mem_filter.mpr ⟨he,hb⟩)
    · exact mem_union_right _ (mem_sdiff.mpr ⟨ha,he⟩)
  have hb := (bounds h).2.2.2
  exact ((card_le_card hsub).trans (card_union_le _ _)).trans (by omega)

theorem dichotomy (h : Ready n) (geo : Geometry n) (a : Atom n) :
    Fits (SieveRates.scrap n) a ∨ SubgroupCase (budgetLabels (SieveRates.cutoff n) (rounds n)) a := by
  by_cases fits : Fits (SieveRates.scrap n) a
  · exact Or.inl fits
  right
  by_contra high
  have hD : 1≤rounds n := Nat.succ_pos _
  have h4 : 1≤rounds n^4 := Nat.pow_pos hD
  have hm : 0<SieveRates.cutoff n := (Nat.mul_pos (Nat.mul_pos (by decide : 0<100) h4) h.mpos).trans_le h.room
  have hsmall : budgetLabels (narrow n) (rounds n) ≤ budgetLabels (SieveRates.cutoff n) (rounds n) :=
    (by have h1 := (bounds h).1; have h2 := (bounds h).2.2.2; omega)
  have hres : Residual (SieveRates.scrap n) (narrow n) (rounds n) a := by
    refine ⟨fits,?_⟩
    rintro ⟨g,u,proper,small⟩
    exact high ⟨g,u,proper,small.trans hsmall⟩
  obtain ⟨q,u,hq,hd,hb,hf,_⟩ := residual_interval h.large h.mpos (rounds_ok n) hres
  have hlarge := unfit_dense (unfit_orient fits u)
  obtain ⟨Y,hy,free,small,large,short⟩ := trim h hlarge hq hd hb hf
  obtain ⟨g,v,C,lo,hi,hc,hl,lh,ht,hlo,cover,hcost⟩ :=
    geo q hq hd hb Y free large short (escaped h high small)
  obtain ⟨sub,hs⟩ := transfer hy small hcost hc
  obtain ⟨U,labelsU,band⟩ := realize sub cover
  have small' := (card_le_card (union_subset_union labelsU (Subset.refl _))).trans_lt hs
  have large' : SieveRates.cutoff n ≤ (Sparse.support (orient v (orient u a)).val).card := by
    rw [Dense.support_orient]
    have := (bounds h).2.2.1
    omega
  obtain ⟨X,apart,proper,capX,num⟩ := remainder small' large'
  have he := payment (Nat.pos_of_mem_divisors g.property) hm
    (Nat.le_of_dvd (NeZero.pos n) (Nat.dvd_of_mem_divisors g.property)) hl hlo
  apply unfit_orient fits u
  apply strip_fits
  refine ⟨g,v,U,X,lo,hi,SieveRates.cutoff n/g.val+1,hl,lh,ht,band,apart,proper,capX,
    Nat.succ_pos _,?_⟩
  have hb' : SieveRates.cutoff n ≤ budgetLabels (SieveRates.cutoff n) (rounds n) := by
    have := (bounds h).2.2.2
    omega
  exact (add_le_add_right (add_le_add_right (num.trans hb') _) _).trans (he.trans h.budget)

theorem structure_of_geometry (geo : ∀ᶠ n in atTop, ∀ [NeZero n], Geometry n) :
    ∀ᶠ n in atTop, ∀ [NeZero n],
      StructureAt n (SieveRates.scrap n) (SieveRates.cutoff n) (rounds n) := by
  filter_upwards [ready,geo] with n h hg
  intro inst q a _ _ _ _ _
  exact dichotomy h hg a

end
end A002956.Shape
