import A002956.LiftedParts
import A002956.Occurrences

namespace A002956.LiftedParts
open Records Finset
noncomputable section
variable {g q b : ℕ}

/-- A zero-sum-free sequence has at least its length plus one subset sums.
Insert one term at a time, shifting all previous sums and reserving zero. -/
theorem partial_sums {ι G : Type*} [AddCommGroup G] (S : Finset ι) (f : ι → G)
    (free : ∀ U ⊆ S, (∑ i ∈ U, f i)=0 → U=∅) :
    ∃ T : Finset G, T.card = S.card+1 ∧ ∀ y∈T, ∃ U ⊆ S, (∑ i∈U, f i)=y := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    refine ⟨{0},by simp,?_⟩
    intro y hy
    exact ⟨∅,Subset.rfl,by simpa using (mem_singleton.mp hy).symm⟩
  | insert a S ha ih =>
    obtain ⟨T,ht,repr⟩ := ih (fun U hu => free U (hu.trans (subset_insert _ _)))
    let p (z : G) := f a+z
    have hz : 0∉T.image p := by
      intro h
      obtain ⟨z,hz,e⟩ := mem_image.mp h
      obtain ⟨U,hU,hu⟩ := repr z hz
      have bad := free (insert a U) (insert_subset_insert a hU)
        (by rw [sum_insert (fun h => ha (hU h)),hu]; exact e)
      exact (insert_ne_empty a U) bad
    refine ⟨insert 0 (T.image p),?_,?_⟩
    · rw [card_insert_of_not_mem hz,card_image_of_injective _ (show Function.Injective p from
        fun _ _ h => add_left_cancel h),ht,card_insert_of_not_mem ha]
    · intro y hy
      rcases mem_insert.mp hy with e | he
      · exact ⟨∅,empty_subset _,by simp [e]⟩
      obtain ⟨z,hz,rfl⟩ := mem_image.mp he
      obtain ⟨U,hU,hu⟩ := repr z hz
      exact ⟨insert a U,insert_subset_insert a hU,by rw [sum_insert (fun h => ha (hU h)),hu]⟩

def kern (hq : 0<q) (i : Fin g) : Fin (g*q) := ⟨i.val*q,Nat.mul_lt_mul_of_pos_right i.isLt hq⟩

theorem kern_mod (hq : 0<q) (i : Fin g) : (kern hq i).val%q=0 := by
  simp [kern]

abbrev KO (hq : 0<q) (a : Local (g*q) q b) := Σ i : Fin g, Fin (a.val.val (kern hq i))

theorem kernel_length (hg : 0<g) (hq : 0<q) (a : Local (g*q) q b) :
    (∑ i : Fin g, a.val.val (kern hq i)) < g := by
  classical
  letI : NeZero g := ⟨hg.ne'⟩
  let inc (j : KO hq a) : Occ a.val := ⟨kern hq j.1,j.2⟩
  have hinj : Function.Injective inc := by
    rintro ⟨i,x⟩ ⟨j,y⟩ e
    have hf : i.val*q = j.val*q := congrArg (fun t : Occ a.val => t.1.val) e
    have he := Fin.ext (Nat.eq_of_mul_eq_mul_right hq hf) (n:=g) (a:=i) (b:=j)
    subst j
    have hw : x.val=y.val := congrArg (fun t : Occ a.val => t.2.val) e
    rw [Fin.ext hw]
  let f (j : KO hq a) : ZMod g := (j.1.val:ZMod g)
  have free (U : Finset (KO hq a)) (_h : U ⊆ univ) (hz : (∑ j∈U, f j)=0) : U=∅ := by
    have hd : g ∣ ∑ j∈U, j.1.val := by
      rw [← ZMod.natCast_zmod_eq_zero_iff_dvd,Nat.cast_sum]
      exact hz
    have zero : ∑ j ∈ U.image inc, label a.val j = 0 := by
      rw [sum_image hinj.injOn]
      have h := (ZMod.natCast_zmod_eq_zero_iff_dvd _ _).mpr (Nat.mul_dvd_mul_right hd q)
      rw [Finset.sum_mul,Nat.cast_sum] at h
      exact h
    obtain empty | all := occurrence_minimal a.val _ zero
    · exact image_eq_empty.mp empty
    have he : (∑ i ∈ U.image inc, wt q a.val i) = 0 := by
      apply sum_eq_zero
      intro i hi
      obtain ⟨j,_,rfl⟩ := mem_image.mp hi
      change rep q (kern hq j.1).val=0
      rw [rep_eq_centered,kern_mod]; simp
    rw [all] at he
    have hq0 := (occurrence_sum a.val (fun i => rep q i.val)).symm.trans he
    change signedTotal q a.val.val = 0 at hq0
    rw [a.property.1] at hq0
    omega
  obtain ⟨T,ht,_⟩ := partial_sums univ f free
  have hh := card_le_univ T
  rw [ht,card_univ,ZMod.card] at hh
  simpa only [KO,Fintype.card_sigma,Fintype.card_fin] using hh

abbrev KernelCode (g : ℕ) := {f : Fin g → ℕ // (∑ i, f i)<g}

/-- Encode the successive cumulative counts by a subset of [0,2g). -/
def marks (v : KernelCode g) (i : Fin g) : Fin (2*g) :=
  ⟨i.val + ∑ j ∈ Iic i, v.val j, by
    have hh := Finset.sum_le_sum_of_subset_of_nonneg (subset_univ (Iic i))
      (f:=v.val) (fun _ _ _ => Nat.zero_le _)
    have := v.property
    omega⟩

theorem mark_mono (v : KernelCode g) : StrictMono (marks v) := by
  intro i j hij
  have hh := Finset.sum_le_sum_of_subset_of_nonneg (Iic_subset_Iic.mpr hij.le)
    (f:=v.val) (fun _ _ _ => Nat.zero_le _)
  exact Fin.mk_lt_mk.mpr (Nat.add_lt_add_of_lt_of_le hij hh)

theorem marks_injective : Function.Injective (fun v : KernelCode g => Set.range (marks v)) := by
  intro u v eq
  have he := ((mark_mono u).range_inj (mark_mono v)).mp eq
  apply Subtype.ext
  funext i
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    have h := congrArg Fin.val (congrFun he i)
    dsimp only [marks] at h
    have prior : (∑ j∈Iio i, u.val j)=∑ j∈Iio i, v.val j :=
      sum_congr rfl (fun j hj => ih j (mem_Iio.mp hj))
    rw [← Iio_insert, sum_insert not_mem_Iio_self, sum_insert not_mem_Iio_self,prior] at h
    omega

instance kernel_finite (g : ℕ) : Finite (KernelCode g) :=
  Finite.of_injective _ marks_injective

theorem kernel_card (g : ℕ) : Nat.card (KernelCode g) ≤ 4^g := by
  have h := Nat.card_le_card_of_injective _ (marks_injective (g:=g))
  rw [Nat.card_eq_fintype_card (α:=Set (Fin (2*g))),Fintype.card_set,Fintype.card_fin,pow_mul] at h
  exact h

end
end A002956.LiftedParts
