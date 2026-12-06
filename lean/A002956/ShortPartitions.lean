import A002956.Partitions
import A002956.Local
import Mathlib.Combinatorics.Enumerative.Partition

namespace A002956

open Multiset
/-- Partitions whose parts are all in the positive half of the centered interval. -/
def Short {n : ℕ} (p : Nat.Partition n) : Prop := ∀ x ∈ p.parts, 2*x ≤ n
abbrev ShortPart (n : ℕ) := {p : Nat.Partition n // Short p}

private theorem partSize_injective {n : ℕ} : Function.Injective (@partSize n) := by
  intro a b h
  have ha := a.isLt
  have hb := b.isLt
  apply Fin.ext
  unfold partSize at h
  split_ifs at h <;> omega

private def partsOf {n : ℕ} (v : Counts n) : Multiset ℕ :=
  ∑ i : Fin n, Multiset.replicate (v i) (partSize i)

private theorem partsOf_count {n : ℕ} (v : Counts n) (i : Fin n) :
    (partsOf v).count (partSize i) = v i := by
  classical
  simp only [partsOf, Multiset.count_sum', Multiset.count_replicate, partSize_injective.eq_iff]
  simp

private theorem partCount_le (n : ℕ) : partitions 1 n ≤ Nat.card (Nat.Partition n) := by
  let f (p : {p : Colored 1 n // partWeight p = n}) : Nat.Partition n :=
    { parts := partsOf (ordinaryCounts p.val)
      parts_pos := by
        intro i hi
        rw [partsOf, Finset.mem_sum] at hi
        obtain ⟨j,_,hj⟩ := hi
        have e := Multiset.eq_of_mem_replicate hj
        simpa [e] using size_pos j
      parts_sum := by
        change Multiset.sumAddMonoidHom _ = n
        rw [partsOf, map_sum]
        simpa [Multiset.sumAddMonoidHom, mass, mul_comm, Multiset.sum_replicate] using
          (ordinary_mass p.val).trans p.property }
  apply Nat.card_le_card_of_injective f
  intro p q h
  apply Subtype.ext
  funext ⟨i,j⟩
  have hj : j = 0 := Subsingleton.elim _ _
  subst j
  apply Fin.ext
  simpa [f, partsOf_count, ordinaryCounts] using
    congrArg (fun z : Nat.Partition n => z.parts.count (partSize i)) h

private theorem value_le_sum {s : Multiset ℕ} {i : ℕ} (hi : i ∈ s) : i ≤ s.sum := by
  obtain ⟨t,rfl⟩ := Multiset.exists_cons_of_mem hi
  simp

private def shortVec {n : ℕ} (p : ShortPart n) : Counts n := fun i => p.val.parts.count i.val

private theorem shortWeight {n : ℕ} (p : ShortPart n) : weight (shortVec p) = n := by
  classical
  have hs (j : ℕ) (hj : j ∈ p.val.parts) : j < n := by
    have := p.property j hj
    have := p.val.parts_pos hj
    omega
  unfold weight shortVec
  rw [Fin.sum_univ_eq_sum_range (fun j => j * p.val.parts.count j)]
  have H : p.val.parts.toFinset ⊆ Finset.range n := by
    intro j hj
    exact Finset.mem_range.mpr (hs j (by simpa using hj))
  rw [← Finset.sum_subset H (fun j _ hj => by
    have h : j ∉ p.val.parts := by simpa using hj
    simp [Multiset.count_eq_zero.mpr h])]
  apply Eq.trans _ p.val.parts_sum
  simpa [mul_comm] using (Finset.sum_multiset_map_count p.val.parts (fun j => j)).symm

private theorem shortData {n : ℕ} (hn : 0<n) (p : ShortPart n) :
    IsAtom (shortVec p) ∧ signedTotal n (shortVec p) = n ∧ negativeMass n (shortVec p) = 0 := by
  have support (i : Fin n) (hi : shortVec p i ≠ 0) : 0 < i.val ∧ 2*i.val ≤ n := by
    have hm : i.val ∈ p.val.parts := Multiset.count_pos.mp (Nat.pos_of_ne_zero hi)
    exact ⟨p.val.parts_pos hm,p.property _ hm⟩
  have eqmass : mass (shortVec p) = weight (shortVec p) := by
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : shortVec p i = 0
    · simp [hi]
    · simp [partSize, (support i hi).1.ne']
  have hrep (i : Fin n) (hi : shortVec p i ≠ 0) : rep n i.val = (i.val:ℤ) := by
    rw [rep_eq_centered, Nat.mod_eq_of_lt i.isLt, if_neg (by have := (support i hi).2; omega)]
    simp
  have hw := shortWeight p
  have hx : shortVec p ≠ 0 := by intro h; simp [h, weight] at hw; omega
  refine ⟨⟨hx, by rw [hw], ?_⟩, ?_, ?_⟩
  · intro w hle hw0 hd
    by_contra hne
    have hlt := mass_strict hle hne
    have hpos := mass_strict (u := (0 : Counts n)) (v := w) (fun _ => Nat.zero_le _) (Ne.symm hw0)
    have hz : mass (0 : Counts n) = 0 := by simp [mass]
    rw [hz] at hpos
    have := Nat.le_of_dvd hpos ((dvd_weight_iff_mass _).mp hd)
    omega
  · apply Eq.trans _ (congrArg (fun t : ℕ => (t:ℤ)) hw)
    unfold signedTotal weight
    push_cast
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : shortVec p i = 0
    · simp [hi]
    · rw [hrep i hi]
  · apply Finset.sum_eq_zero
    intro i _
    by_cases hi : shortVec p i = 0
    · simp [hi]
    · simp [hrep i hi]

theorem short_le_local {n : ℕ} (hn : 0<n) : Nat.card (ShortPart n) ≤ localCount 1 0 n := by
  rw [localCount, one_mul]
  unfold localAt
  simp only [Nat.cast_zero]
  let f (p : ShortPart n) : {v : {v : Counts n // IsAtom v} //
      signedTotal n v.val = n ∧ negativeMass n v.val = 0} :=
    ⟨⟨shortVec p,(shortData hn p).1⟩,(shortData hn p).2⟩
  apply Nat.card_le_card_of_injective f
  intro p q h
  apply Subtype.ext
  apply Nat.Partition.ext
  ext x
  by_cases hx : x < n
  · exact congrFun (congrArg (fun z => z.val.val) h) ⟨x,hx⟩
  · have absent (t : ShortPart n) : x ∉ t.val.parts := by
      intro hh
      have := t.property _ hh
      omega
    simp [Multiset.count_eq_zero.mpr (absent p), Multiset.count_eq_zero.mpr (absent q)]

/-- The uncolored zero-defect row counts exactly the ordinary partitions with
all parts in the positive half of the centered interval. -/
theorem local_zero_eq_short {n : ℕ} (hn : 0<n) :
    localCount 1 0 n = Nat.card (ShortPart n) := by
  classical
  apply le_antisymm _ (short_le_local hn)
  rw [localCount, one_mul]
  unfold localAt
  let U := {v : {v : Counts n // IsAtom v} //
    signedTotal n v.val=n ∧ negativeMass n v.val=(0:ℕ)}
  have supp (x : U) (i : Fin n) (hi : x.val.val i ≠ 0) : 0 < i.val ∧ 2*i.val≤n := by
    have nonneg (j : Fin n) : 0 ≤ max 0 (-rep n j.val) * (x.val.val j:ℤ) :=
      mul_nonneg (le_max_left _ _) (by positivity)
    have hh := Finset.single_le_sum (s := Finset.univ) (fun j _ => nonneg j) (Finset.mem_univ i)
    change _ ≤ negativeMass n x.val.val at hh
    rw [x.property.2] at hh
    have hc : (0:ℤ)<x.val.val i := by exact_mod_cast Nat.pos_of_ne_zero hi
    have hp : 0≤rep n i.val := by
      by_contra! h
      have := mul_pos ((neg_pos.mpr h).trans_le (le_max_right 0 _)) hc
      omega
    have hsmall : 2*i.val≤n := by
      by_contra! h
      rw [rep_eq_centered, Nat.mod_eq_of_lt i.isLt, if_pos h] at hp
      have := i.isLt
      omega
    refine ⟨?_, hsmall⟩
    by_contra! bad
    have hz : i.val=0 := by omega
    let z : Counts n := Pi.single i 1
    have hzle : z ≤ x.val.val := by
      intro j
      by_cases hj : j=i
      · subst j; simp [z]; omega
      · simp [z, Pi.single_eq_of_ne hj]
    have hz0 : z ≠ 0 := by intro h; simpa [z] using congrFun h i
    have he := x.val.property.2.2 z hzle hz0 (by simp [z,weight_single,hz])
    have ht := x.property.1
    rw [← he] at ht
    simp [signedTotal,z,Pi.single_apply,mul_ite,rep_eq_centered,hz] at ht
    omega
  let f (x : U) : ShortPart n := by
    let v := x.val.val
    have agree (i : Fin n) : (partSize i:ℤ) * v i = rep n i.val * v i := by
      by_cases h : v i=0
      · simp [h]
      · obtain ⟨hp,hle⟩ := supp x i h
        simp [partSize,hp.ne',rep_eq_centered,Nat.mod_eq_of_lt i.isLt,not_lt.mpr hle]
    have hm : mass v = n := by
      have e : (mass v : ℤ) = signedTotal n v := by
        unfold mass signedTotal
        push_cast
        exact Finset.sum_congr rfl (fun i _ => agree i)
      exact_mod_cast e.trans x.property.1
    refine ⟨⟨partsOf v,?_,?_⟩,?_⟩
    · intro k hk
      rw [partsOf,Finset.mem_sum] at hk
      obtain ⟨i,_,hi⟩ := hk
      rw [Multiset.eq_of_mem_replicate hi]
      exact size_pos i
    · change Multiset.sumAddMonoidHom _ = n
      rw [partsOf,map_sum]
      simpa [Multiset.sumAddMonoidHom,mass,mul_comm] using hm
    · intro k hk
      change k ∈ partsOf v at hk
      rw [partsOf,Finset.mem_sum] at hk
      obtain ⟨i,_,hi⟩ := hk
      have hz : v i ≠ 0 := by intro h; simp [h] at hi
      obtain ⟨hp,hle⟩ := supp x i hz
      simpa [Multiset.eq_of_mem_replicate hi,partSize,hp.ne'] using hle
  apply Nat.card_le_card_of_injective f
  intro x y h
  apply Subtype.ext
  apply Subtype.ext
  funext i
  simpa [f,partsOf_count] using
    congrArg (fun t : ShortPart n => t.val.parts.count (partSize i)) h

private theorem positive_card_le_sum (s : Multiset ℕ) (h : ∀ x ∈ s, 0 < x) :
    s.card ≤ s.sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    have ha := h a (by simp)
    have hh := ih (fun x hx => h x (Multiset.mem_cons_of_mem hx))
    simp only [Multiset.card_cons, Multiset.sum_cons]
    omega

private theorem succ_sum (s : Multiset ℕ) : (s.map Nat.succ).sum = s.sum + s.card := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih => simp [ih]; omega

private def packRest (s : Multiset ℕ) (L : ℕ) : Multiset ℕ :=
  s.map Nat.succ + Multiset.replicate (L-s.card) 1

private def unpackRest (s : Multiset ℕ) : Multiset ℕ :=
  (s.filter (· ≠ 1)).map Nat.pred

private theorem unpack_pack (s : Multiset ℕ) (h : ∀ x ∈ s, 0<x) (L : ℕ) :
    unpackRest (packRest s L) = s := by
  have h1 : (s.map Nat.succ).filter (· ≠ 1) = s.map Nat.succ := by
    apply Multiset.filter_eq_self.mpr
    intro j hj
    obtain ⟨i,hi,rfl⟩ := Multiset.mem_map.mp hj
    have := h i hi
    omega
  have h2 : (Multiset.replicate (L - s.card) 1).filter (· ≠ 1) = 0 := by
    apply Multiset.filter_eq_nil.mpr
    intro a ha
    simp [Multiset.eq_of_mem_replicate ha]
  simp [unpackRest, packRest, Multiset.filter_add, h1, h2, Multiset.map_map, Function.comp_def]

private def decode {n : ℕ} (z : Fin 3 × ShortPart n) : Multiset ℕ :=
  if z.1=0 then z.2.val.parts else if z.1=1 then
    let r := unpackRest z.2.val.parts
    (n-r.sum) ::ₘ r
  else {n-n/2,n/2}

private theorem can_decode {n : ℕ} (hn : 2≤n) (p : Nat.Partition n) :
    ∃ z : Fin 3 × ShortPart n, decode z = p.parts := by
  classical
  by_cases h : Short p
  · exact ⟨(0,⟨p,h⟩),rfl⟩
  unfold Short at h
  push_neg at h
  obtain ⟨L,hL,hbig⟩ := h
  obtain ⟨s,hs⟩ := Multiset.exists_cons_of_mem hL
  have tot : L + s.sum = n := by simpa [hs] using p.parts_sum
  have pos (x : ℕ) (hx : x ∈ s) : 0<x := p.parts_pos (hs ▸ Multiset.mem_cons_of_mem hx)
  by_cases hmax : ∀ x ∈ s, 2*(x+1) ≤ n
  · have cm := positive_card_le_sum s pos
    let v : Nat.Partition n := {
      parts := packRest s L
      parts_pos := by
        intro x hx
        obtain h | h := Multiset.mem_add.mp hx
        · obtain ⟨y,_,rfl⟩ := Multiset.mem_map.mp h; omega
        · simp [Multiset.eq_of_mem_replicate h]
      parts_sum := by
        simp only [packRest, Multiset.sum_add, succ_sum, Multiset.sum_replicate, nsmul_eq_mul,
          mul_one]
        change s.sum + s.card + (L-s.card) = n
        omega }
    have short : Short v := by
      intro x hx
      obtain h | h := Multiset.mem_add.mp hx
      · obtain ⟨y,hy,rfl⟩ := Multiset.mem_map.mp h
        exact hmax _ hy
      · rw [Multiset.eq_of_mem_replicate h]; omega
    refine ⟨(1,⟨v,short⟩),?_⟩
    simp [decode, v, unpack_pack s pos, hs, show n-s.sum=L by omega]
  · push_neg at hmax
    obtain ⟨x,hx,hxBig⟩ := hmax
    obtain ⟨t,ht⟩ := Multiset.exists_cons_of_mem hx
    have hh : L + (x + t.sum) = n := by simpa [ht] using tot
    have xt : x = n/2 := by omega
    have Lt : L = n-n/2 := by omega
    have ht0 : t = 0 := by
      apply Classical.byContradiction
      intro htne
      obtain ⟨y,hy⟩ := Multiset.exists_mem_of_ne_zero htne
      have hm := pos y (ht ▸ Multiset.mem_cons_of_mem hy)
      have hle := value_le_sum hy
      omega
    let ones : Nat.Partition n := {
      parts := Multiset.replicate n 1
      parts_pos := fun hx => by simp [Multiset.eq_of_mem_replicate hx]
      parts_sum := by simp }
    have ok : Short ones := fun x hx => by rw [Multiset.eq_of_mem_replicate hx]; omega
    exact ⟨(2,⟨ones,ok⟩),by simp [decode, hs, ht, ht0, xt, Lt]⟩

/-- Uniform finite lower comparison. One of three tags and a short partition encode
any partition. The third tag covers the exceptional pair when n is odd. -/
theorem partition_le_three_local {n : ℕ} (hn : 2 ≤ n) :
    partitions 1 n ≤ 3 * localCount 1 0 n := by
  classical
  choose f hf using fun p : Nat.Partition n => can_decode hn p
  have hinj : Function.Injective f := by
    intro p q he
    apply Nat.Partition.ext
    rw [← hf p, ← hf q, he]
  calc
    partitions 1 n ≤ Nat.card (Nat.Partition n) := partCount_le n
    _ ≤ Nat.card (Fin 3 × ShortPart n) := Nat.card_le_card_of_injective f hinj
    _ = 3 * Nat.card (ShortPart n) := by simp [Nat.card_prod, Nat.card_eq_fintype_card]
    _ ≤ _ := Nat.mul_le_mul_left _ (short_le_local (by omega))

end A002956
