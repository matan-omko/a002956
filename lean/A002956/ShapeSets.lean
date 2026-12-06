import A002956.ShapeTrim

namespace A002956.Shape
open Records Near Descent Finset Filter Asymptotics
noncomputable section
variable {n q : ℕ}

/-- The finite geometric problem uses sets throughout, so it requires
no multiplicity estimates or minimality tests on multisets. -/
def Free (Y : Finset (Fin n)) : Prop :=
  ∀ T ⊆ Y, (∑ i ∈ T, (i.val:ZMod n))=0 → T=∅

theorem free_of_reserved {a : Atom n} {j : Fin n} (hj : j∈Sparse.support a.val) :
    Free ((Sparse.support a.val).erase j) := by
  intro T ht hz
  let v : Counts n := fun i => if i∈T then 1 else 0
  have hv : v≤a.val := by
    intro i
    unfold v
    split
    · next hi =>
      exact Nat.pos_of_ne_zero (mem_filter.mp (mem_erase.mp (ht hi)).2).2
    · exact Nat.zero_le _
  have hsum : (weight v : ZMod n) = 0 := by
    unfold weight v
    simp only [mul_ite,mul_one,mul_zero,← sum_filter]
    simpa using hz
  have div := (ZMod.natCast_zmod_eq_zero_iff_dvd _ n).mp hsum
  by_contra he
  obtain ⟨i,hi⟩ := nonempty_iff_ne_empty.mpr he
  have vv : v≠0 := by intro h; have := congrFun h i; simp [v,hi] at this
  have eq := a.property.2.2 v hv vv div
  have hn : j∉T := fun h => (mem_erase.mp (ht h)).1 rfl
  apply (mem_filter.mp hj).2
  rw [← eq]
  simp [v,hn]

theorem count_far {a : Atom n} (m d q : ℕ) :
    ((Sparse.support a.val).filter (fun i => (d:ℤ)*q < (m:ℤ)*|rep q i.val|)).card ≤
      Fourier.outliers q m d a := by
  let E := (Sparse.support a.val).filter (fun i => (d:ℤ)*q < (m:ℤ)*|rep q i.val|)
  have e : E.card = ∑ i : Fin n, if i∈E then 1 else 0 := by simp [← sum_filter]
  change E.card ≤ _
  rw [e,Fourier.outliers]
  apply sum_le_sum
  intro i _
  split
  · next hi =>
    obtain ⟨hs,hh⟩ := mem_filter.mp hi
    rw [if_pos hh]
    exact Nat.pos_of_ne_zero (mem_filter.mp hs).2
  · exact Nat.zero_le _

theorem kernel_small {a : Atom n} (h : Ready n) (hq : 1<q) (hd : q∣n)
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

theorem trim {a : Atom n} (h : Ready n) (large : SieveRates.scrap n < (Sparse.support a.val).card)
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
  have hk : K.card ≤ supportLimit (rounds n) (cap n+1) := kernel_small h hq hd hb
  have hr : (A \ Y).card ≤ E.card+K.card+1 := by
    have sub : A \ Y ⊆ R := by
      intro i hi
      by_contra h
      exact (mem_sdiff.mp hi).2 (mem_sdiff.mpr ⟨(mem_sdiff.mp hi).1,h⟩)
    exact (card_le_card sub).trans ((card_insert_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) 1))
  obtain ⟨hf,hk',hs,_⟩ := bounds h
  have hstrict : 2*(A \ Y).card < SieveRates.cutoff n := by
    have hp := h.kpos
    have hD : 1≤rounds n := Nat.succ_pos _
    have h1 : 1≤(rounds n)^4*narrow n := Nat.mul_pos (Nat.pow_pos hD) h.mpos
    have hD' : 100≤SieveRates.cutoff n := by linarith [h.room]
    have hg : 4*E.card+4 ≤ SieveRates.cutoff n := by
      have hD4 : 1≤rounds n^4 := Nat.pow_pos hD
      have hu := Nat.mul_le_mul_right (narrow n) (Nat.pow_le_pow_right hD (show 3≤4 by decide))
      unfold budgetLabels at he
      linarith [h.room]
    have h2 : 4*K.card+4 ≤ SieveRates.cutoff n := by
      have hl := limit_le hD (Nat.succ_pos (cap n))
      linarith [h.room',Nat.le_mul_of_pos_right (rounds n ^ 4) hp]
    omega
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

end
end A002956.Shape
