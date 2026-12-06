import A002956.Occurrences
import A002956.Reduction
import Mathlib.NumberTheory.Divisors

namespace A002956.Records
open Filter Asymptotics
noncomputable section

variable {n : ℕ} [NeZero n]

omit [NeZero n] in
theorem full_div (g : n.divisors) : n/g.val ∣ n :=
  Nat.div_dvd_of_dvd (Nat.dvd_of_mem_divisors g.property)

def unitIndex (g : n.divisors) :
    Fin (Nat.totient (n/g.val)) ≃ (ZMod (n/g.val))ˣ := by
  have qp := Nat.div_pos (Nat.le_of_dvd (NeZero.pos n) (Nat.dvd_of_mem_divisors g.property))
    (Nat.pos_of_mem_divisors g.property)
  letI : NeZero (n/g.val) := ⟨qp.ne'⟩
  exact (Fintype.equivFinOfCardEq (ZMod.card_units_eq_totient (n/g.val))).symm

def fullLift (g : n.divisors) (i : Fin (Nat.totient (n/g.val))) : (ZMod n)ˣ :=
  Classical.choose (ZMod.unitsMap_surjective (full_div g) (unitIndex g i))

theorem fullLift_spec (g : n.divisors) (i : Fin (Nat.totient (n/g.val))) :
    ZMod.unitsMap (full_div g) (fullLift g i) = unitIndex g i :=
  Classical.choose_spec (ZMod.unitsMap_surjective (full_div g) (unitIndex g i))

/-- The threshold K may be chosen separately at each kernel size. A zero
threshold simply excludes that kernel from the core search. -/
def CoreFound (K : ℕ → ℕ) (a : Atom n) :=
  ∃ g : n.divisors, ∃ u : (ZMod n)ˣ, HasCore (full_div g) (orient u a) (K g.val)

def dropped (K : ℕ → ℕ) (g : ℕ) :=
  (Finset.range (K g)).filter (fun b => 9 ≤ quarterCost g b)

abbrev Extra (K : ℕ → ℕ) (n : ℕ) :=
  Σ g : n.divisors, Fin (Nat.totient (n/g.val)) ×
    (Σ b : dropped K g.val, Local n (n/g.val) b.val)

def extraCount (K : ℕ → ℕ) (n : ℕ) : ℕ :=
  ∑ g ∈ n.divisors, (n/g).totient * ∑ b ∈ dropped K g, localCount g b (n/g)

theorem count_extra (K : ℕ → ℕ) (n : ℕ) : Nat.card (Extra K n) = extraCount K n := by
  unfold Extra extraCount
  rw [Nat.card_sigma]
  simp only [Nat.card_prod,Nat.card_sigma,Nat.card_eq_fintype_card (α := Fin _),Fintype.card_fin]
  rw [← Finset.sum_coe_sort n.divisors (fun g =>
    (n/g).totient * ∑ b ∈ dropped K g, localCount g b (n/g))]
  apply Finset.sum_congr rfl
  intro g _
  rw [← Finset.sum_coe_sort (dropped K g.val) (fun b => localCount g.val b (n/g.val))]
  simp only [localCount,Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors g.property)]
  rfl

def projectExtra {K : ℕ → ℕ} (r : Extra K n) : Atom n :=
  orient (fullLift r.1 r.2.1) r.2.2.2.val

/-- Every uncovered atom possessing a core has an omitted representation.
The construction uses exactly one lift per quotient unit. -/
theorem omitted_of_core {K : ℕ → ℕ} {a : Atom n} (h : CoreFound K a) (lost : ¬Covered a) :
    ∃ r : Extra K n, projectExtra r = a := by
  obtain ⟨g,u,core⟩ := h
  obtain ⟨ht,hm⟩ := core_local core
  let q := n/g.val
  let mass := negativeMass q (orient u a).val
  have hp : 0 ≤ mass := Finset.sum_nonneg fun i _ => mul_nonneg (le_max_left _ _) (by positivity)
  have he : mass = (mass.toNat:ℤ) := (Int.toNat_of_nonneg hp).symm
  have hsmall : mass.toNat < K g.val := by
    change mass < (K g.val:ℤ) at hm
    omega
  have hcost : 9 ≤ quarterCost g.val mass.toNat := by
    by_contra! low
    have hg := Nat.pos_of_mem_divisors g.property
    obtain ⟨hg9,hb⟩ := (defect_cutoff hg).mp low
    let d : divisors n := ⟨g.val, Finset.mem_filter.mpr
      ⟨Finset.mem_Icc.mpr ⟨hg,hg9⟩,Nat.dvd_of_mem_divisors g.property⟩⟩
    apply lost
    refine ⟨d,u,ht,?_⟩
    change mass ≤ (maxDefect g.val:ℤ)
    exact he.trans_le (by exact_mod_cast hb)
  let b : dropped K g.val := ⟨mass.toNat,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hsmall,hcost⟩⟩
  let i := (unitIndex g).symm (ZMod.unitsMap (full_div g) u⁻¹)
  let v := (fullLift g i)⁻¹
  have hu : ZMod.unitsMap (full_div g) v = ZMod.unitsMap (full_div g) u := by
    simp only [v,map_inv,fullLift_spec,i,Equiv.apply_symm_apply,inv_inv]
  have hs : signedTotal q (orient v a).val = q :=
    (reorient (full_div g) hu a id).trans ht
  have hn : negativeMass q (orient v a).val = b.val :=
    (reorient (full_div g) hu a (fun z => max 0 (-z))).trans he
  exact ⟨⟨g,i,b,orient v a,hs,hn⟩,orient_inv (fullLift g i) a⟩

theorem missing_bound (K : ℕ → ℕ) :
    missing (@forget n _) ≤ Nat.card {a : Atom n // ¬CoreFound K a} + extraCount K n := by
  classical
  rw [missed_eq,← count_extra]
  let D := {a : Atom n // ¬CoreFound K a} ⊕ Extra K n
  let read : D → Atom n := Sum.elim Subtype.val projectExtra
  have repr (a : {a : Atom n // ¬Covered a}) : ∃ r : D, read r=a.val := by
    by_cases h : CoreFound K a.val
    · obtain ⟨r,e⟩ := omitted_of_core h a.property
      exact ⟨Sum.inr r,e⟩
    · exact ⟨Sum.inl ⟨a.val,h⟩,rfl⟩
  choose encode hencode using repr
  have inj : Function.Injective encode := fun a b e =>
    Subtype.ext ((hencode a).symm.trans ((congrArg read e).trans (hencode b)))
  exact (Nat.card_le_card_of_injective encode inj).trans_eq Nat.card_sum

/-- A finite majorant with three explicit counts. There is no regularity
assumption on a given atom or chosen orientation in this inequality. -/
def errorCount (K : ℕ → ℕ → ℕ) (J H C : ℕ → ℕ) (n : ℕ) : ℝ :=
  if h : n=0 then 0 else
    letI : NeZero n := ⟨h⟩
    ((Nat.card {a : Atom n // ¬CoreFound (K n) a} + extraCount (K n) n +
      irregular (J n) (H n) (C n) n : ℕ) : ℝ)

theorem exceptional_le (K : ℕ → ℕ → ℕ) (J H C : ℕ → ℕ) (n : ℕ) :
    exceptional n ≤ errorCount K J H C n := by
  by_cases hn : n=0
  · simp [hn,exceptional,errorCount]
  · letI : NeZero n := ⟨hn⟩
    simp only [exceptional,errorCount,dif_neg hn]
    exact_mod_cast Nat.add_le_add (missing_bound (n:=n) (K n))
      (excess_bound (n:=n) (J n) (H n) (C n))

theorem exceptional_of_counts {K : ℕ → ℕ → ℕ} {J H C : ℕ → ℕ}
    (h : errorCount K J H C =O[atTop] remainderScale) :
    exceptional =O[atTop] remainderScale := by
  apply IsBigO.trans _ h
  apply isBigO_iff.mpr
  refine ⟨1,Eventually.of_forall fun n => ?_⟩
  have pos : 0 ≤ exceptional n := by
    unfold exceptional
    split
    · exact le_rfl
    · positivity
  rw [Real.norm_eq_abs,abs_of_nonneg pos,one_mul,Real.norm_eq_abs]
  exact (exceptional_le K J H C n).trans (le_abs_self _)

theorem targets_of_core_counts {K : ℕ → ℕ → ℕ} {J H C : ℕ → ℕ}
    (counts : errorCount K J H C =O[atTop] remainderScale)
    (localCounts : ∀ g ∈ rows, (fun n => localRow g n - rawRow g n) =O[atTop] remainderScale)
    (tails : ∀ g ∈ rows, tailRow g =O[atTop] remainderScale)
    (analytic : ColoredAsymptotics) : Target E ∧ Target F :=
  targets_of_counts (exceptional_of_counts counts) localCounts tails analytic

end
end A002956.Records
