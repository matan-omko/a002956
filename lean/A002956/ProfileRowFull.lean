import A002956.ProfileRowModel

namespace A002956.ProfileRow
open Balance LiftedParts Finset
noncomputable section

variable {g b q : ℕ}

/-- A bounded record of all nonpositive labels. -/
def Reads (hq : 0<q) (l : Ledger g b) (v : Counts (g*q)) : Prop :=
  ∀ i : Fin (g*q), rep q i.val≤0 →
    (∀ hl : -(b:ℤ)≤rep q i.val,
      (l (⟨(-rep q i.val).toNat,by omega⟩,
         ⟨i.val/q,(Nat.div_lt_iff_lt_mul hq).mpr i.isLt⟩)).val=v i) ∧
    (rep q i.val < -(b:ℤ) → v i=0)

/-- The second component permits every positive weight through q+b.
The first component combines the nonpositive entries with the portion
of that partition through floor(q/2), for the signed-zero tests. -/
structure Checks (g b q : ℕ) (v : Counts (g*q)) (p : Counts (g*(q+b))) : Prop where
  mass : Packets.mass (size (q+b)) p=q+b
  neg : negativeMass q v=b
  safe : ∀ w : Counts (g*q), w≤v → w≠0 → g*q∣weight w → signedTotal q w ≠ 0
  matchPos : ∀ hq : 0<q, ∀ i : Fin (g*q), 0<rep q i.val → p (stretch hq b i)=v i
  bounded : ∀ hq : 0<q, ∃ l : Ledger g b, Reads hq l v

abbrev Full (g b q : ℕ) :=
  {x : Counts (g*q) × Counts (g*(q+b)) // Checks g b q x.1 x.2}

def count (g b q : ℕ) := Nat.card (Full g b q)

def IsShort (x : Full g b q) := Small q x.val.2 b

theorem actual_checks (hg : 0<g) (hq : 0<q) (v : Pool g b q) :
    Checks g b q v.val (expand hq b v.val) := by
  refine ⟨(expand_mass hq b v.val).trans (pmass v.property),v.property.negative,
    v.property.safe,?_,?_⟩
  · intro _ i hi
    rw [expand_at]
    exact if_pos hi
  · intro _
    refine ⟨ledger hg hq v,?_⟩
    intro i hi
    refine ⟨read_ledger hg hq v i hi,?_⟩
    intro h
    by_contra he
    exact (not_le.mpr h) (low_copy hg hq v.property i hi he).1

theorem short_exact (hq : 0<q) (x : Full g b q) (h : IsShort x) :
    expand hq b x.val.1 = x.val.2 := by
  funext j
  by_cases hs : 2*size (q+b) j≤q
  · obtain ⟨i,hi,rfl⟩ := short_index hq j hs
    rw [expand_at,x.property.matchPos hq i hi]
    exact if_pos hi
  have ha : expand hq b x.val.1 j=0 :=
    Classical.byContradiction (fun he => hs (expand_short hq b x.val.1 j he))
  have hb : x.val.2 j=0 := Classical.byContradiction (fun he => hs (h j he))
  rw [ha,hb]

theorem decoded (hq : 0<q) (x : Full g b q) (h : IsShort x) :
    Eligible q b x.val.1 := by
  refine ⟨?_,x.property.neg,x.property.safe⟩
  have hp : Packets.mass (size q) (positive q x.val.1)=q+b := by
    rw [← expand_mass hq b,short_exact hq x h,x.property.mass]
  have he : (Packets.mass (size q) (positive q x.val.1):ℤ) =
      signedTotal q x.val.1 + negativeMass q x.val.1 := by
    unfold Packets.mass signedTotal negativeMass
    rw [Nat.cast_sum,← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    by_cases hi : 0 < rep q i.val
    · simp [positive,hi,pos_size i hi,max_eq_left (neg_nonpos.mpr hi.le)]
    · simp [positive,hi,max_eq_right (neg_nonneg.mpr (le_of_not_gt hi)),neg_mul]
  rw [x.property.neg,hp] at he
  omega

def shortEquiv (hg : 0<g) (hq : 0<q) (b : ℕ) :
    Pool g b q ≃ {x : Full g b q // IsShort x} where
  toFun v := ⟨⟨(v.val,expand hq b v.val),actual_checks hg hq v⟩,expand_short hq b v.val⟩
  invFun x := ⟨x.val.val.1,decoded hq x.val x.property⟩
  left_inv _ := rfl
  right_inv x := Subtype.ext (Subtype.ext (Prod.ext rfl (short_exact hq x.val x.property)))

def code (hq : 0<q) (x : Full g b q) : Ledger g b := Classical.choose (x.property.bounded hq)

theorem recorded (hq : 0<q) (x y : Full g b q) (hl : code hq x=code hq y)
    (hp : x.val.2=y.val.2) : x=y := by
  apply Subtype.ext
  refine Prod.ext ?_ hp
  funext i
  by_cases h : 0<rep q i.val
  · rw [← x.property.matchPos hq i h,hp,y.property.matchPos hq i h]
  have hx : Reads hq (code hq x) x.val.1 := Classical.choose_spec (x.property.bounded hq)
  have hy : Reads hq (code hq y) y.val.1 := Classical.choose_spec (y.property.bounded hq)
  rw [hl] at hx
  by_cases hh : -(b:ℤ)≤rep q i.val
  · exact ((hx i (by omega)).1 hh).symm.trans ((hy i (by omega)).1 hh)
  · rw [(hx i (by omega)).2 (by omega),(hy i (by omega)).2 (by omega)]

def longList (g b q : ℕ) :=
  (Sieve.restricted (@size (g*(q+b)) (q+b)) (q+b) 0 ∅).filter
    (fun v => ∃ i ∈ longTypes (g*(q+b)) (q+b) (q/2), 0<v i)

theorem tail_member (hq : 0<q) (x : Full g b q) (h : ¬IsShort x) :
    x.val.2 ∈ longList g b q := by
  apply mem_filter.mpr
  refine ⟨(Sieve.mem_restricted _ (fun i => (size_bounds (by omega : 0<q+b) i).1)
    _ _ _ _).mpr ⟨x.property.mass,by simp⟩,?_⟩
  unfold IsShort Small at h
  push_neg at h
  obtain ⟨j,hj,hs⟩ := h
  exact ⟨j,mem_filter.mpr ⟨mem_univ _,by omega⟩,Nat.pos_of_ne_zero hj⟩

theorem tail_card (hg : 0<g) (hq : 0<q) (b : ℕ) :
    freeCount g b q ≤ count g b q ∧
    count g b q ≤ freeCount g b q + Nat.card (Ledger g b)*(longList g b q).card := by
  classical
  let Tail := {x : Full g b q // ¬IsShort x}
  let enc (x : Tail) : Ledger g b × ↥(longList g b q) :=
    (code hq x.val,⟨x.val.val.2,tail_member hq x.val x.property⟩)
  have inj : Function.Injective enc := by
    intro x y he
    exact Subtype.ext (recorded hq _ _ (congrArg Prod.fst he)
      (congrArg (fun z => z.2.val) he))
  letI : Finite Tail := Finite.of_injective _ inj
  letI : Finite (Pool g b q) := finite_pool hg hq b
  letI : Finite {x : Full g b q // IsShort x} := Finite.of_equiv _ (shortEquiv hg hq b)
  have he : count g b q=freeCount g b q+Nat.card Tail := by
    rw [count,freeCount,Nat.card_congr (shortEquiv hg hq b),← Nat.card_sum]
    exact (Nat.card_congr (Equiv.sumCompl IsShort)).symm
  have hc := Nat.card_le_card_of_injective enc inj
  rw [Nat.card_prod,Nat.card_eq_fintype_card (α:=↥(longList g b q)),Fintype.card_coe] at hc
  rw [he]
  exact ⟨Nat.le_add_right _ _,Nat.add_le_add_left hc _⟩

end
end A002956.ProfileRow
