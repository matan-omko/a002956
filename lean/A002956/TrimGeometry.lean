import A002956.WindowCertificate

namespace A002956.Trim
open Records Near Descent Finset Shape
noncomputable section
variable {n q : ℕ}

/-- Use the cubic cost for occurrences and reserve the fourth power for
the much smaller kernel-support term. -/
structure ShapeReady (n : ℕ) : Prop where
  large : 1<n
  kpos : 1≤cap n
  mpos : 1≤narrow n
  room : 5*(rounds n)^3*narrow n ≤ SieveRates.cutoff n
  room' : 1000*(rounds n)^4*cap n ≤ SieveRates.cutoff n
  budget : 17*(rounds n)^4*SieveRates.cutoff n ≤ SieveRates.scrap n
  small : ∀ q g : ℕ, n=g*q → narrow n≤rounds n*q → g≤(cap n)^2

private theorem trim_bounds (h : ShapeReady n) :
    budgetLabels (narrow n) (rounds n) ≤ SieveRates.cutoff n ∧
    2*SieveRates.cutoff n ≤ SieveRates.scrap n ∧
    2*SieveRates.cutoff n ≤ budgetLabels (SieveRates.cutoff n) (rounds n) := by
  have hd1 : 1≤rounds n := Nat.succ_pos _
  have hd4 : 1≤rounds n^4 := Nat.pow_pos hd1
  have h3 : 1≤rounds n^3 := Nat.pow_pos hd1
  have hu : 1≤rounds n^3*narrow n := Nat.mul_pos h3 h.mpos
  unfold budgetLabels
  refine ⟨by linarith only [h.room,hu],?_,?_⟩
  · linarith only [h.budget,Nat.le_mul_of_pos_left (SieveRates.cutoff n) hd4]
  · linarith only [Nat.le_mul_of_pos_left (SieveRates.cutoff n) h3]

private theorem cubic_kernel {a : Atom n} (h : ShapeReady n) (hq : 1<q) (hd : q∣n)
    (hb : narrow n≤rounds n*q) :
    ((Sparse.support a.val).filter (fun i => i.val%q=0)).card ≤
      supportLimit (rounds n) (cap n+1) := by
  obtain ⟨g,ng⟩ := hd
  rw [mul_comm] at ng
  have hn : 0<n := Nat.zero_lt_of_lt h.large
  have gp : 0<g := Nat.pos_of_mul_pos_right (show 0<g*q by omega)
  have gne : g≤n := (Nat.le_mul_of_pos_right g (show 0<q by omega)).trans_eq ng.symm
  have hsq := h.small q g ng hb
  have hg : Nat.sqrt g≤cap n := by nlinarith [Nat.sqrt_le' g]
  have ht : rounds g ≤ rounds n := Nat.succ_le_succ (Nat.log_mono_right gne)
  apply (kernel_support a ng gp (by omega)).trans
  unfold supportLimit
  gcongr

private theorem cubic_trim {a : Atom n} (h : ShapeReady n) (large : SieveRates.scrap n < (Sparse.support a.val).card)
    (hq : 1<q) (hd : q∣n) (hb : narrow n≤rounds n*q)
    (few : Fourier.outliers q (narrow n) (rounds n) a ≤ budgetLabels (narrow n) (rounds n)) :
    ∃ Y ⊆ Sparse.support a.val, Free Y ∧
      2*((Sparse.support a.val) \ Y).card < SieveRates.cutoff n ∧
      SieveRates.scrap n < 2*Y.card ∧
      ∀ i ∈ Y, i.val%q≠0 ∧ (narrow n:ℤ)*|rep q i.val|≤(rounds n:ℤ)*q := by
  classical
  let A := Sparse.support a.val
  let E := A.filter (fun i => (rounds n:ℤ)*q < (narrow n:ℤ)*|rep q i.val|)
  let K := A.filter (fun i => i.val%q=0)
  obtain ⟨j,hj⟩ := card_pos.mp (Nat.zero_lt_of_lt large)
  let R := insert j (E ∪ K)
  let Y := A \ R
  have he : E.card ≤ budgetLabels (narrow n) (rounds n) := (count_far _ _ _).trans few
  have hk : K.card ≤ supportLimit (rounds n) (cap n+1) := cubic_kernel h hq hd hb
  have hr : (A \ Y).card ≤ E.card+K.card+1 := by
    have sub : A \ Y ⊆ R := by
      intro i hi
      by_contra h
      exact (mem_sdiff.mp hi).2 (mem_sdiff.mpr ⟨(mem_sdiff.mp hi).1,h⟩)
    exact (card_le_card sub).trans ((card_insert_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) 1))
  have hs := (trim_bounds h).2.1
  have hstrict : 2*(A \ Y).card < SieveRates.cutoff n := by
    have hp := h.kpos
    have hD : 1≤rounds n := Nat.succ_pos _
    have hD4 : 1 ≤ (rounds n)^4 := Nat.pow_pos hD
    have hc := Nat.le_mul_of_pos_right (rounds n ^ 4) hp
    have hl := limit_le hD (Nat.succ_pos (cap n))
    unfold budgetLabels at he
    linarith only [hr,he,hk,hl,hc,hD4,h.room,h.room']
  refine ⟨Y,sdiff_subset,?_,hstrict,?_,?_⟩
  · have sm : Y ⊆ A.erase j := by
      intro i hi
      obtain ⟨ha,hb'⟩ := mem_sdiff.mp hi
      exact mem_erase.mpr ⟨by intro e; subst i; exact hb' (mem_insert_self _ _),ha⟩
    exact fun T ht => free_of_reserved hj T (ht.trans sm)
  · have heq : (A \ Y).card+Y.card=A.card := card_sdiff_add_card_eq_card sdiff_subset
    change SieveRates.scrap n < A.card at large
    omega
  intro i hi
  obtain ⟨ha,hb'⟩ := mem_sdiff.mp hi
  exact ⟨fun e => hb' (mem_insert_of_mem (mem_union_right _ (mem_filter.mpr ⟨ha,e⟩))),
    le_of_not_gt (fun e => hb' (mem_insert_of_mem (mem_union_left _ (mem_filter.mpr ⟨ha,e⟩))))⟩

variable [NeZero n]

private theorem cubic_escaped {a : Atom n} {u : (ZMod n)ˣ} {Y : Finset (Fin n)}
    (h : ShapeReady n)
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
  have hb := (trim_bounds h).2.2
  exact ((card_le_card hsub).trans (card_union_le _ _)).trans (by omega)

theorem dichotomy (h : ShapeReady n) (geo : Geometry n) (a : Atom n) :
    Fits (SieveRates.scrap n) a ∨ SubgroupCase (budgetLabels (SieveRates.cutoff n) (rounds n)) a := by
  by_cases fits : Fits (SieveRates.scrap n) a
  · exact Or.inl fits
  right
  by_contra high
  have hD : 1≤rounds n := Nat.succ_pos _
  have h4 : 1≤rounds n^3 := Nat.pow_pos hD
  have hm : 0<SieveRates.cutoff n := (Nat.mul_pos (Nat.mul_pos (by decide : 0<5) h4) h.mpos).trans_le h.room
  have hsmall : budgetLabels (narrow n) (rounds n) ≤ budgetLabels (SieveRates.cutoff n) (rounds n) :=
    (by have h1 := (trim_bounds h).1; have h2 := (trim_bounds h).2.2; omega)
  have hres : Residual (SieveRates.scrap n) (narrow n) (rounds n) a := by
    refine ⟨fits,?_⟩
    rintro ⟨g,u,proper,small⟩
    exact high ⟨g,u,proper,small.trans hsmall⟩
  obtain ⟨q,u,hq,hd,hb,hf,_⟩ := residual_interval h.large h.mpos (rounds_ok n) hres
  have hlarge := unfit_dense (unfit_orient fits u)
  obtain ⟨Y,hy,free,small,large,short⟩ := cubic_trim h hlarge hq hd hb hf
  obtain ⟨g,v,C,lo,hi,hc,hl,lh,ht,hlo,cover,hcost⟩ :=
    geo q hq hd hb Y free large short (cubic_escaped h high small)
  obtain ⟨sub,hs⟩ := transfer hy small hcost hc
  obtain ⟨U,labelsU,band⟩ := realize sub cover
  have small' := (card_le_card (union_subset_union labelsU (Subset.refl _))).trans_lt hs
  have large' : SieveRates.cutoff n ≤ (Sparse.support (orient v (orient u a)).val).card := by
    rw [Dense.support_orient]
    have := (trim_bounds h).2.1
    omega
  obtain ⟨X,apart,proper,capX,num⟩ := remainder small' large'
  have he := payment (Nat.pos_of_mem_divisors g.property) hm
    (Nat.le_of_dvd (NeZero.pos n) (Nat.dvd_of_mem_divisors g.property)) hl hlo
  apply unfit_orient fits u
  apply strip_fits
  refine ⟨g,v,U,X,lo,hi,SieveRates.cutoff n/g.val+1,hl,lh,ht,band,apart,proper,capX,
    Nat.succ_pos _,?_⟩
  have hb' : SieveRates.cutoff n ≤ budgetLabels (SieveRates.cutoff n) (rounds n) := by
    have := (trim_bounds h).2.2
    omega
  exact (add_le_add_right (add_le_add_right (num.trans hb') _) _).trans (he.trans h.budget)

end
end A002956.Trim
