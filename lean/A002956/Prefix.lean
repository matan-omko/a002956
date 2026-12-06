import A002956.Memo

namespace A002956.Prefix
open Multiset Memo

/-- Every integer through the total mass is a subset sum. -/
def Complete (P : Multiset ℕ) := ∀ u ≤ P.sum, ∃ A ≤ P, A.sum = u

/-- The next available label lies beyond the first gap. -/
def Split (S P : Multiset ℕ) := Complete P ∧ ∃ T, S=P+T ∧ ∀ x ∈ T, P.sum+1 < x

variable {P T S A : Multiset ℕ}

theorem mass_le (h : A ≤ P) : A.sum ≤ P.sum := by
  obtain ⟨T,rfl⟩ := Multiset.le_iff_exists_add.mp h
  rw [sum_add]
  omega

theorem complete_zero : Complete 0 := by
  intro u hu
  exact ⟨0,le_rfl,by simp at hu; simp [hu]⟩

theorem Complete.cons (h : Complete P) {x : ℕ} (hx : x ≤ P.sum+1) :
    Complete (x ::ₘ P) := by
  intro u hu
  rw [sum_cons] at hu
  by_cases he : u ≤ P.sum
  · obtain ⟨A,hA,rfl⟩ := h u he
    exact ⟨A,hA.trans (le_cons_self _ _),rfl⟩
  · obtain ⟨A,hA,hv⟩ := h (u-x) (by omega)
    exact ⟨x ::ₘ A,cons_le_cons _ hA,by rw [sum_cons]; omega⟩

private theorem initial (T : Multiset ℕ) :
    ∀ P, Complete P → ∃ Q, Split (P+T) Q := by
  induction T using Multiset.strongInductionOn with
  | ih T ih =>
    intro P hp
    by_cases he : ∀ x ∈ T, P.sum+1 < x
    · exact ⟨P,hp,T,rfl,he⟩
    push_neg at he
    obtain ⟨x,hx,hu⟩ := he
    obtain ⟨U,rfl⟩ := exists_cons_of_mem hx
    rw [add_cons,←cons_add]
    exact ih U (lt_cons_self _ _) _ (hp.cons hu)

private theorem small_part {Q : Multiset ℕ} (h : S=P+T) (ht : ∀ x ∈ T, P.sum+1 < x)
    (hq : Q ≤ S) (hu : Q.sum ≤ P.sum+1) : Q ≤ P := by
  subst S
  rw [le_iff_count] at hq ⊢
  intro x
  by_cases hx : x ∈ Q
  · have hn : x ∉ T := fun hm => by have := ht x hm; have := le_sum_of_mem hx; omega
    simpa only [count_add,count_eq_zero.mpr hn,add_zero] using hq x
  · rw [count_eq_zero.mpr hx]; omega

private theorem maximal (hp : Split S P) (hq : Complete A) (ha : A ≤ S) : A ≤ P := by
  obtain ⟨_,T,h,ht⟩ := hp
  apply small_part h ht ha
  by_contra! he
  obtain ⟨B,hb,hu⟩ := hq (P.sum+1) he.le
  have := mass_le (small_part h ht (hb.trans ha) hu.le)
  omega

theorem unique_split (S : Multiset ℕ) : ∃! P, Split S P := by
  obtain ⟨P,hp⟩ := initial S 0 complete_zero
  rw [zero_add] at hp
  have sub {A : Multiset ℕ} (h : Split S A) : A ≤ S :=
    Multiset.le_iff_exists_add.mpr ⟨h.2.choose,h.2.choose_spec.1⟩
  exact ⟨P,hp,fun Q hq => le_antisymm (maximal hp hq.1 (sub hq)) (maximal hq hp.1 (sub hp))⟩

theorem complete_cons_iff {x : ℕ} (hx : ∀ y ∈ P, y ≤ x) :
    Complete (x ::ₘ P) ↔ Complete P ∧ x ≤ P.sum+1 := by
  refine ⟨fun hc => ?_,fun h => h.1.cons h.2⟩
  obtain ⟨Q,hQ,_⟩ := unique_split P
  obtain ⟨h,T,rfl,ht⟩ := hQ
  have hu : x ≤ Q.sum+1 := by
    by_contra! hf
    have hs : Split (x ::ₘ (Q+T)) Q :=
      ⟨h,x ::ₘ T,by rw [add_cons],by simp only [mem_cons]; rintro y (rfl|hy); exact hf; exact ht y hy⟩
    have := mass_le (maximal hs hc le_rfl)
    rw [sum_cons,sum_add] at this
    omega
  have he : T=0 := by
    by_contra ht'
    obtain ⟨y,hy⟩ := exists_mem_of_ne_zero ht'
    have := hx y (mem_add.mpr (Or.inr hy))
    have := ht y hy
    omega
  simpa [he] using And.intro h hu

theorem Split.disjoint (hs : Split S P) (he : S=P+T) :
    Disjoint P.toFinset T.toFinset := by
  obtain ⟨_,R,hr,ht⟩ := hs
  obtain rfl := add_left_cancel (he.symm.trans hr)
  exact Finset.disjoint_left.mpr fun x hx hy => by
    have := le_sum_of_mem (mem_toFinset.mp hx)
    have := ht x (mem_toFinset.mp hy)
    omega

variable {m : ℕ}

def reduce (m : ℕ) (P : Multiset ℕ) : Multiset (ZMod m) := P.map Nat.cast

theorem sum_reduce (m : ℕ) (P : Multiset ℕ) : (reduce m P).sum = P.sum :=
  (Nat.cast_multiset_sum P).symm

theorem positive_mass (hp : ∀ x ∈ P, 0 < x) (ha : A ≤ P) (hne : A ≠ 0) :
    0 < A.sum := by
  obtain ⟨x,hx⟩ := exists_mem_of_ne_zero hne
  exact (hp _ (mem_of_le ha hx)).trans_le (le_sum_of_mem hx)

theorem free (hp : ∀ x ∈ P, 0 < x) (hm : P.sum < m) : Free (reduce m P) := by
  intro B hb hn he
  obtain ⟨A,ha,rfl⟩ := lift_part Nat.cast hb
  rw [←Nat.cast_multiset_sum] at he
  have hd := (ZMod.natCast_zmod_eq_zero_iff_dvd _ _).mp he
  exact (not_le.mpr ((mass_le ha).trans_lt hm))
    (Nat.le_of_dvd (positive_mass hp ha (fun e => hn (by simp [e]))) hd)

theorem Complete.mask (hc : Complete P) (m : ℕ) (x : ZMod m) :
    Reflect.forbidden (reduce m P) x ↔ ∃ u ≤ P.sum, (u:ZMod m) = -x := by
  constructor
  · rintro ⟨B,hb,he⟩
    obtain ⟨A,ha,rfl⟩ := lift_part Nat.cast hb
    exact ⟨A.sum,mass_le ha,(Nat.cast_multiset_sum A).trans he⟩
  · rintro ⟨u,hu,he⟩
    obtain ⟨A,ha,rfl⟩ := hc u hu
    exact ⟨A.map Nat.cast,map_le_map ha,(Nat.cast_multiset_sum A).symm.trans he⟩

theorem Complete.tail (hc : Complete P) (hp : ∀ x ∈ P, 0 < x) (hm : P.sum < m)
    {E : Multiset (ZMod m)} (he : E ≠ 0) :
    Atom (reduce m P + E) ↔
      Closes (fun x : ZMod m => ∃ u ≤ P.sum, (u:ZMod m) = -x) (-↑P.sum) E := by
  rw [completion_iff (free hp hm) he,sum_reduce,show Reflect.forbidden (reduce m P) =
    (fun x => ∃ u ≤ P.sum, (u:ZMod m) = -x) from funext fun x => propext (hc.mask m x)]

/-- Positive complete prefixes of equal mass induce the same completion language. -/
theorem merge {Q : Multiset ℕ} (hc : Complete P) (hd : Complete Q)
    (hp : ∀ x ∈ P, 0 < x) (hq : ∀ x ∈ Q, 0 < x) (hm : P.sum < m)
    (heq : P.sum = Q.sum) {E : Multiset (ZMod m)} (he : E ≠ 0) :
    Atom (reduce m P + E) ↔ Atom (reduce m Q + E) := by
  rw [hc.tail hp hm he,hd.tail hq (heq ▸ hm) he,heq]

private theorem mass_pos_lt (hp : ∀ x ∈ P, 0 < x) (ha : A < P) :
    A.sum < P.sum := by
  obtain ⟨B,hB⟩ := Multiset.le_iff_exists_add.mp ha.le
  have hn : B ≠ 0 := by intro h; exact ha.ne (by simpa [h] using hB.symm)
  have h := positive_mass hp (show B ≤ P by rw [hB]; exact le_add_self) hn
  rw [hB,sum_add]
  omega

theorem atom_exact (hp : ∀ x ∈ P, 0 < x) (hm : 0 < m) (he : P.sum = m) :
    Atom (reduce m P) := by
  refine ⟨?_,by rw [sum_reduce,he,ZMod.natCast_self],?_⟩
  · intro h
    rw [reduce,map_eq_zero] at h
    simp [h] at he
    omega
  intro B hB hn h
  obtain ⟨A,ha,rfl⟩ := lift_part Nat.cast hB.le
  have hl := mass_pos_lt hp (lt_of_le_of_ne ha (fun e => hB.ne (by rw [e]; rfl)))
  rw [←Nat.cast_multiset_sum] at h
  have hd := (ZMod.natCast_zmod_eq_zero_iff_dvd _ _).mp h
  have := Nat.le_of_dvd (positive_mass hp ha (fun e => hn (by simp [e]))) hd
  omega

theorem Complete.bound (hc : Complete P) (hm : 0 < m) {E : Multiset (ZMod m)}
    (ha : Atom (reduce m P + E)) : P.sum ≤ m ∧ (P.sum = m → E = 0) := by
  suffices m ≤ P.sum → P.sum = m ∧ E = 0 by
    exact ⟨by by_contra! h; exact h.ne (this h.le).1.symm,fun h => (this h.ge).2⟩
  intro hh
  obtain ⟨B,hb,he⟩ := hc m hh
  have hs : reduce m B ≤ reduce m P + E := (map_le_map hb).trans (le_add_right _ _)
  have hn : reduce m B ≠ 0 := by
    intro h
    rw [reduce,map_eq_zero] at h
    simp [h] at he
    omega
  have heq : reduce m B = reduce m P + E :=
    (eq_of_le_of_not_lt hs (fun ht =>
      ha.2.2 _ ht hn (by rw [sum_reduce,he,ZMod.natCast_self])))
  have ht : B.card = P.card + E.card := by
    simpa only [reduce,card_add,card_map] using congrArg Multiset.card heq
  have := card_le_card hb
  have hbp := eq_of_le_of_card_le hb (by omega)
  exact ⟨hbp ▸ he,card_eq_zero.mp (by omega)⟩

end A002956.Prefix
