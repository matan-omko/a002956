import A002956.Basic
import A002956.Collisions

/-! Maximal multiplicities and tie counts for disjoint portions of a multiset. -/

namespace A002956.PrimeTies

open Finset

variable {G : Type*} [DecidableEq G]

/-- Largest multiplicity, with the value zero for an empty multiset. -/
def peak (s : Multiset G) : ℕ := s.toFinset.sup (fun i => s.count i)

/-- Labels actually present and attaining the largest multiplicity. -/
def top (s : Multiset G) : Finset G := s.toFinset.filter (fun i => s.count i = peak s)

def ties (s : Multiset G) : ℕ := (top s).card

@[simp] theorem peak_zero : peak (0 : Multiset G) = 0 := by simp [peak]
@[simp] theorem top_zero : top (0 : Multiset G) = ∅ := by simp [top]
@[simp] theorem ties_zero : ties (0 : Multiset G) = 0 := by simp [ties]

theorem count_le_peak (s : Multiset G) (i : G) : s.count i ≤ peak s := by
  by_cases hi : i ∈ s
  · exact Finset.le_sup (f := fun j => s.count j) (Multiset.mem_toFinset.mpr hi)
  · rw [Multiset.count_eq_zero.mpr hi]
    exact Nat.zero_le _

theorem mem_top {s : Multiset G} {i : G} :
    i ∈ top s ↔ i ∈ s.toFinset ∧ s.count i = peak s := mem_filter

theorem peak_pos {s : Multiset G} (hs : s ≠ 0) : 0 < peak s := by
  obtain ⟨i, hi⟩ := Multiset.exists_mem_of_ne_zero hs
  exact (Multiset.count_pos.mpr hi).trans_le (count_le_peak s i)

theorem top_eq_univ_filter [Fintype G] {s : Multiset G} (hs : s ≠ 0) :
    top s = Finset.univ.filter (fun i => ∀ j, s.count j ≤ s.count i) := by
  ext i
  rw [mem_top, mem_filter, and_iff_right (mem_univ _)]
  constructor
  · rintro ⟨_, hi⟩ j
    rw [hi]
    exact count_le_peak _ _
  · intro h
    have he : s.count i = peak s := le_antisymm (count_le_peak _ _)
      (Finset.sup_le (fun j _ => h j))
    exact ⟨Multiset.mem_toFinset.mpr (Multiset.count_pos.mp (he.symm ▸ peak_pos hs)), he⟩

variable {P T : Multiset G} {i : G}

theorem count_left (h : Disjoint P.toFinset T.toFinset) (hi : i ∈ P.toFinset) :
    (P + T).count i = P.count i := by
  have hm : i ∉ T := fun hm => Finset.disjoint_left.mp h hi (Multiset.mem_toFinset.mpr hm)
  rw [Multiset.count_add, Multiset.count_eq_zero.mpr hm, add_zero]

theorem count_right (h : Disjoint P.toFinset T.toFinset) (hi : i ∈ T.toFinset) :
    (P + T).count i = T.count i := by
  rw [add_comm, count_left h.symm hi]

theorem peak_add (h : Disjoint P.toFinset T.toFinset) :
    peak (P + T) = max (peak P) (peak T) := by
  apply le_antisymm
  · apply Finset.sup_le
    intro j hj
    rw [Multiset.toFinset_add] at hj
    rcases mem_union.mp hj with hj | hj
    · rw [count_left h hj]
      exact (count_le_peak _ _).trans (le_max_left _ _)
    · rw [count_right h hj]
      exact (count_le_peak _ _).trans (le_max_right _ _)
  · apply max_le
    · apply Finset.sup_le
      intro j hj
      rw [← count_left h hj]
      exact count_le_peak _ _
    · apply Finset.sup_le
      intro j hj
      rw [← count_right h hj]
      exact count_le_peak _ _

theorem mem_top_add_iff (h : Disjoint P.toFinset T.toFinset) (hi : i ∈ top P) :
    i ∈ top (P + T) ↔ peak T ≤ peak P := by
  obtain ⟨hip, he⟩ := mem_top.mp hi
  rw [mem_top, Multiset.toFinset_add, mem_union, and_iff_right (Or.inl hip),
    count_left h hip, he, peak_add h, eq_comm, max_eq_left_iff]

theorem top_add (h : Disjoint P.toFinset T.toFinset) (hk : peak T ≤ peak P) :
    top (P + T) = top P ∪ (if peak P = peak T then top T else ∅) := by
  ext j
  rw [mem_top, Multiset.toFinset_add, mem_union, peak_add h, max_eq_left hk, mem_union]
  constructor
  · rintro ⟨hj | hj, he⟩
    · rw [count_left h hj] at he
      exact Or.inl (mem_top.mpr ⟨hj, he⟩)
    · rw [count_right h hj] at he
      have ht := count_le_peak T j
      have hp : peak P = peak T := by omega
      rw [if_pos hp]
      exact Or.inr (mem_top.mpr ⟨hj, he.trans hp⟩)
  · rintro (hj | hj)
    · obtain ⟨hm, he⟩ := mem_top.mp hj
      exact ⟨Or.inl hm, (count_left h hm).trans he⟩
    · split_ifs at hj with hp
      · obtain ⟨hm, he⟩ := mem_top.mp hj
        exact ⟨Or.inr hm, (count_right h hm).trans (he.trans hp.symm)⟩
      · simp at hj

theorem ties_add (h : Disjoint P.toFinset T.toFinset) (hk : peak T ≤ peak P) :
    ties (P + T) = ties P + if peak P = peak T then ties T else 0 := by
  have hd : Disjoint (top P) (top T) := h.mono (filter_subset _ _) (filter_subset _ _)
  unfold ties
  rw [top_add h hk]
  split_ifs
  · exact card_union_of_disjoint hd
  · simp

theorem amalgamate (h : Disjoint P.toFinset T.toFinset) (hi : i ∈ top P) :
    (i ∈ top (P + T) ↔ peak T ≤ peak P) ∧
    (peak T ≤ peak P → ties (P + T) = ties P + if peak P = peak T then ties T else 0) :=
  ⟨mem_top_add_iff h hi, ties_add h⟩

end A002956.PrimeTies

/-!
# Counting by a most frequent unit label

An equivariant collection of tied pivots allows several normalized objects
from a single orbit. Double counting the incidences avoids any assumption
that the group acts freely.
-/

namespace A002956.PrimePivot
open Finset Records
noncomputable section

section General
variable {G X : Type*} [Group G] [Fintype G] [DecidableEq G] [Fintype X] [MulAction G X]
  (top : X → Finset G)
  (equiv : ∀ (u : G) (x : X), top (u • x) = (top x).image (u * ·))

include equiv in
theorem double_count {R : Type*} [CommSemiring R] (f : ℕ → R) :
    ∑ x : X, ((top x).card : R) * f (top x).card =
      (Fintype.card G : R) * ∑ x : X with 1 ∈ top x, f (top x).card := by
  have col (u : G) : (∑ x : X with u ∈ top x, f (top x).card) =
      ∑ x : X with 1 ∈ top x, f (top x).card := by
    rw [sum_filter,sum_filter,← Equiv.sum_comp (MulAction.toPerm u : Equiv.Perm X)
      (fun x => if u ∈ top x then f (top x).card else 0)]
    apply sum_congr rfl
    intro x _
    change (if u ∈ top (u • x) then f (top (u • x)).card else 0) = _
    rw [equiv,card_image_of_injective _ (mul_right_injective u)]
    simp [mem_image]
  calc
    _ = ∑ x : X, ∑ u : G, if u ∈ top x then f (top x).card else 0 := by
      apply sum_congr rfl
      intro x _
      rw [sum_ite_mem,univ_inter,sum_const,nsmul_eq_mul]
    _ = _ := by
      rw [sum_comm]
      simp_rw [← sum_filter,col,sum_const,card_univ,nsmul_eq_mul]

include equiv in
/-- The top rule, with no freeness or orbit-size hypothesis. -/
theorem weighted (hne : ∀ x : X, (top x).Nonempty) :
    (Fintype.card X : ℚ) =
      ∑ x : X with 1 ∈ top x, (Fintype.card G : ℚ) / (top x).card := by
  have h := double_count top equiv (fun t => (1:ℚ) / t)
  have hs (x : X) : ((top x).card : ℚ) * (1 / (top x).card) = 1 := by
    have hp := card_pos.mpr (hne x)
    field_simp
  simp_rw [hs,sum_const,card_univ,nsmul_eq_mul,mul_one,mul_sum,mul_one_div] at h
  exact h

include equiv in
/-- Integral consistency check for each tied multiplicity stratum. -/
theorem tie_size (t : ℕ) :
    t * #{x : X | (top x).card = t} =
      Fintype.card G * #{x : X | 1 ∈ top x ∧ (top x).card = t} := by
  have h := double_count top equiv (fun i => if i = t then (1:ℕ) else 0)
  have hs (i : ℕ) : i * (if i = t then 1 else 0) =
      t * (if i = t then 1 else 0) := by split <;> simp_all only [mul_zero]
  simp only [Nat.cast_id,hs,← mul_sum,sum_boole,filter_filter] at h
  exact h

include equiv in
theorem tie_dvd (t : ℕ) :
    t ∣ Fintype.card G * #{x : X | 1 ∈ top x ∧ (top x).card = t} :=
  ⟨_, (tie_size top equiv t).symm⟩

end General

/-- Atoms on the nonzero residues. Their cardinality is a(n) − 1. -/
abbrev AvoidZero (n : ℕ) [NeZero n] := {v : Atom n // v.val 0 = 0}

variable {n : ℕ} [NeZero n]

theorem cardinal (n : ℕ) [NeZero n] : Nat.card (AvoidZero n) = a n - 1 := by
  classical
  let z : Atom n := ⟨_,zero_residue_atom (NeZero.pos n)⟩
  have hz (v : Atom n) : v.val 0 = 0 ↔ v ≠ z := by
    constructor
    · rintro h rfl
      change (Pi.single (0 : Fin n) 1 : Counts n) 0 = 0 at h
      simp at h
    · intro h
      by_contra hn
      apply h
      apply Subtype.ext
      symm
      apply v.property.2.2 z.val _ z.property.1 z.property.2.1
      intro i
      change (Pi.single (0 : Fin n) 1 : Counts n) i ≤ _
      by_cases hi : i = 0
      · subst i; simpa using Nat.one_le_iff_ne_zero.mpr hn
      · simp [Pi.single_eq_of_ne hi]
  letI := Fintype.ofFinite (Atom n)
  change Nat.card {v : Atom n // v.val 0 = 0} = Nat.card (Atom n) - 1
  rw [Nat.card_congr (Equiv.subtypeEquivRight hz), Nat.card_eq_fintype_card,
    Fintype.card_subtype_compl (fun v : Atom n => v = z), Fintype.card_subtype_eq,
    Nat.card_eq_fintype_card]

private def turn (u : (ZMod n)ˣ) (v : AvoidZero n) : AvoidZero n := by
  refine ⟨orient u v.val,?_⟩
  have h : eunit u 0 = 0 := by
    apply (ZMod.finEquiv n).injective
    rw [← nat_eq_finEquiv,eunit_apply]
    simp
  simpa only [h,v.property] using orient_pull u v.val 0

local instance action : MulAction (ZMod n)ˣ (AvoidZero n) where
  smul := turn
  one_smul v := by
    apply Subtype.ext
    apply Subtype.ext
    funext i
    simpa only [eone] using orient_pull 1 v.val i
  mul_smul u w v := by
    apply Subtype.ext
    apply Subtype.ext
    funext i
    obtain ⟨j,rfl⟩ := (eunit (u*w)).surjective i
    change (orient (u*w) v.val).val _ = (orient u (orient w v.val)).val _
    rw [orient_pull,← emul,orient_pull,orient_pull]

def count (v : AvoidZero n) (u : (ZMod n)ˣ) := v.val.val ((ZMod.finEquiv n).symm u.val)

def top (v : AvoidZero n) : Finset (ZMod n)ˣ :=
  univ.filter (fun i => ∀ j, count v j ≤ count v i)

theorem top_nonempty (v : AvoidZero n) : (top v).Nonempty := by
  obtain ⟨u,hu,h⟩ := exists_max_image univ (count v) univ_nonempty
  exact ⟨u,mem_filter.mpr ⟨hu,fun j => h j (mem_univ _)⟩⟩

private theorem count_turn (u : (ZMod n)ˣ) (v : AvoidZero n) (w : (ZMod n)ˣ) :
    count (u • v) (u*w) = count v w := by
  have h : (ZMod.finEquiv n).symm (u*w).val = eunit u ((ZMod.finEquiv n).symm w.val) := by
    apply (ZMod.finEquiv n).injective
    rw [RingEquiv.apply_symm_apply,← nat_eq_finEquiv,eunit_apply,nat_eq_finEquiv,
      RingEquiv.apply_symm_apply, Units.val_mul]
  unfold count
  rw [h]
  exact orient_pull u v.val _

theorem top_turn (u : (ZMod n)ˣ) (v : AvoidZero n) :
    top (u • v) = (top v).image (u * ·) := by
  ext i
  obtain ⟨w,rfl⟩ := (Equiv.mulLeft u).surjective i
  change u * w ∈ top (u • v) ↔ u * w ∈ (top v).image (u * ·)
  simp only [top,mem_filter,mem_univ,true_and,mem_image,mul_right_inj,exists_eq_right,
    count_turn]
  constructor
  · intro h j
    simpa only [count_turn] using h (u*j)
  · intro h j
    obtain ⟨k,rfl⟩ := (Equiv.mulLeft u).surjective j
    change count (u • v) (u*k) ≤ _
    rw [count_turn]
    exact h k

variable {p : ℕ} [Fact p.Prime]

/-- For prime modulus, every top unit is an occupied residue. -/
theorem top_occupied {v : AvoidZero p} {u : (ZMod p)ˣ} (hu : u ∈ top v) :
    0 < count v u := by
  obtain ⟨i,hi⟩ : ∃ i, v.val.val i ≠ 0 := by
    by_contra! h
    exact v.val.property.1 (funext h)
  have h0 : ZMod.finEquiv p i ≠ 0 := by
    intro h
    have h' : i = 0 := (ZMod.finEquiv p).injective (h.trans (map_zero _).symm)
    exact hi (h' ▸ v.property)
  let w := Units.mk0 (ZMod.finEquiv p i) h0
  have hp : 0 < count v w := by simpa [w,count] using Nat.pos_of_ne_zero hi
  exact hp.trans_le ((mem_filter.mp hu).2 w)

/-- The exact top rule for the zero-avoiding prime-modulus count. -/
theorem prime_weighted (p : ℕ) [Fact p.Prime] :
    letI := Fintype.ofFinite (AvoidZero p)
    ((a p - 1 : ℕ) : ℚ) =
      ∑ v : AvoidZero p with 1 ∈ top v, ((p-1 : ℕ) : ℚ) / (top v).card := by
  letI := Fintype.ofFinite (AvoidZero p)
  rw [← cardinal, Nat.card_eq_fintype_card]
  simpa only [Fintype.card_units,ZMod.card] using
    weighted (top (n:=p)) top_turn top_nonempty

theorem prime_tie_size (p : ℕ) [Fact p.Prime] (t : ℕ) :
    letI := Fintype.ofFinite (AvoidZero p)
    t * #{v : AvoidZero p | (top v).card = t} =
      (p-1) * #{v : AvoidZero p | 1 ∈ top v ∧ (top v).card = t} := by
  letI := Fintype.ofFinite (AvoidZero p)
  simpa only [Fintype.card_units,ZMod.card] using tie_size (top (n:=p)) top_turn t

/-- The largest multiplicity among the unit labels. -/
def peak (v : AvoidZero n) := univ.sup (count v)

theorem peak_eq {v : AvoidZero n} {u : (ZMod n)ˣ} (hu : u ∈ top v) :
    peak v = count v u :=
  le_antisymm (Finset.sup_le fun i _ => (mem_filter.mp hu).2 i) (Finset.le_sup (f := count v) (mem_univ u))

private theorem peak_turn (u : (ZMod n)ˣ) (v : AvoidZero n) :
    peak (u • v) = peak v := by
  obtain ⟨i,hi⟩ := top_nonempty v
  have hui : u*i ∈ top (u • v) := by rw [top_turn]; exact mem_image_of_mem _ hi
  rw [peak_eq hui,peak_eq hi,count_turn]

/-- For a fixed DFS root multiplicity and a fixed positive tie count, the
scaled contribution is integral without combining different roots. -/
theorem prime_bin (p : ℕ) [Fact p.Prime] (m t : ℕ) (ht : 0<t) :
    letI := Fintype.ofFinite (AvoidZero p)
    t * #{v : AvoidZero p | peak v = m ∧ (top v).card = t} =
      (p-1) * #{v : AvoidZero p | 1 ∈ top v ∧ count v 1 = m ∧ (top v).card = t} := by
  letI := Fintype.ofFinite (AvoidZero p)
  let S (v : AvoidZero p) := if peak v = m then top v else ∅
  have he (u : (ZMod p)ˣ) (v : AvoidZero p) : S (u • v) = (S v).image (u * ·) := by
    unfold S
    rw [peak_turn, top_turn]
    split <;> simp
  have h₁ (v : AvoidZero p) : (S v).card = t ↔ peak v = m ∧ (top v).card = t := by
    by_cases h : peak v = m <;> simp [S,h,ht.ne]
  have h₂ (v : AvoidZero p) : 1 ∈ S v ∧ (S v).card = t ↔
      1 ∈ top v ∧ count v 1 = m ∧ (top v).card = t := by
    by_cases h : 1 ∈ top v
    · by_cases hm : peak v = m <;> simp [S,hm,h,←peak_eq h,ht.ne]
    · unfold S
      split <;> simp [h]
  have hr := tie_size S he t
  simp only [Fintype.card_units,ZMod.card] at hr
  rwa [filter_congr (fun v _ => (h₁ v).symm), filter_congr (fun v _ => (h₂ v).symm)]

/-- The same nonzero sequence written as a multiset of unit labels. -/
def bag (v : AvoidZero n) : Multiset (ZMod n)ˣ :=
  ∑ u, Multiset.replicate (count v u) u

@[simp] theorem count_bag (v : AvoidZero n) (u : (ZMod n)ˣ) :
    (bag v).count u = count v u := by
  simp [bag,Multiset.count_sum',Multiset.count_replicate]

theorem bag_ne_zero (v : AvoidZero p) : bag v ≠ 0 := by
  obtain ⟨u,hu⟩ := top_nonempty v
  have h := top_occupied hu
  rw [← count_bag] at h
  intro he
  simp [he] at h

theorem top_bag (v : AvoidZero p) : PrimeTies.top (bag v) = top v := by
  rw [PrimeTies.top_eq_univ_filter (bag_ne_zero v)]
  simp only [count_bag,top]

theorem peak_bag (v : AvoidZero p) : PrimeTies.peak (bag v) = peak v := by
  obtain ⟨u,hu⟩ := top_nonempty v
  rw [peak_eq hu,← count_bag]
  exact (PrimeTies.mem_top.mp (by rwa [top_bag])).2.symm

theorem prime_weighted_bag (p : ℕ) [Fact p.Prime] :
    letI := Fintype.ofFinite (AvoidZero p)
    ((a p - 1 : ℕ) : ℚ) =
      ∑ v : AvoidZero p with 1 ∈ PrimeTies.top (bag v),
        ((p-1 : ℕ) : ℚ) / PrimeTies.ties (bag v) := by
  letI := Fintype.ofFinite (AvoidZero p)
  simpa only [PrimeTies.ties,top_bag] using prime_weighted p

end
end A002956.PrimePivot
