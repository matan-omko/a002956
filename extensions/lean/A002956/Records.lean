import A002956.Asymptotic
import Mathlib.Data.ZMod.Units

open Filter Asymptotics
namespace A002956
namespace Records
noncomputable section

abbrev Atom (n : ℕ) := {v : Counts n // IsAtom v}
abbrev Local (n q b : ℕ) := {v : Atom n // signedTotal q v.val = q ∧ negativeMass q v.val = b}
def divisors (n : ℕ) := rows.filter (· ∣ n)
abbrev Record (n : ℕ) := Σ g : divisors n, Fin (Nat.totient (n/g.val)) ×
  (Σ b : Fin (maxDefect g.val+1), Local n (n/g.val) b.val)

theorem count (n : ℕ) : (Nat.card (Record n) : ℝ) = total localRow n := by
  classical
  unfold total localRow
  simp only [← Finset.sum_filter]
  unfold Record
  rw [Nat.card_sigma]
  push_cast
  rw [Finset.sum_coe_sort (divisors n) (fun g => (Nat.card (Fin (n/g).totient × (Σ b : Fin (maxDefect g+1), Local n (n/g) b.val)) : ℝ))]
  apply Finset.sum_congr rfl
  intro g hg
  have hd : g ∣ n := (Finset.mem_filter.mp hg).2
  rw [Nat.card_prod, Nat.card_sigma, Nat.cast_mul]
  simp only [Nat.card_eq_fintype_card (α := Fin _), Fintype.card_fin, Nat.cast_sum]
  congr 1
  rw [Finset.sum_range]
  simp only [localCount,Nat.mul_div_cancel' hd]
  rfl

def eunit {n : ℕ} [NeZero n] (u : (ZMod n)ˣ) : Equiv.Perm (Fin n) :=
  (ZMod.finEquiv n).toEquiv.trans (u.mulLeft.trans (ZMod.finEquiv n).toEquiv.symm)

theorem nat_eq_finEquiv {n : ℕ} [NeZero n] (i : Fin n) :
    (i.val : ZMod n) = ZMod.finEquiv n i := by
  cases n with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ n => exact Fin.cast_val_eq_self i

private theorem eweight {n : ℕ} [NeZero n] (u : (ZMod n)ˣ) (v : Counts n) :
    (weight (fun i => v ((eunit u).symm i)) : ZMod n) = u.val * (weight v : ZMod n) := by
  unfold weight
  push_cast
  rw [Finset.mul_sum, ← Equiv.sum_comp (eunit u) (fun i : Fin n =>
    (i.val : ZMod n) * (v ((eunit u).symm i) : ZMod n))]
  apply Finset.sum_congr rfl
  intro i _
  simp only [Equiv.symm_apply_apply, nat_eq_finEquiv]
  change (ZMod.finEquiv n) ((ZMod.finEquiv n).symm (u.val * (ZMod.finEquiv n i))) * _ = _
  rw [RingEquiv.apply_symm_apply, mul_assoc]

def orient {n : ℕ} [NeZero n] (u : (ZMod n)ˣ) (v : Atom n) : Atom n := by
  let e := eunit u
  let t : Counts n := fun i => v.val (e.symm i)
  refine ⟨t, ?_, ?_, ?_⟩
  · intro hz
    apply v.property.1
    funext i
    simpa [t,e] using congrFun hz (e i)
  · apply (ZMod.natCast_zmod_eq_zero_iff_dvd _ n).mp
    rw [eweight, (ZMod.natCast_zmod_eq_zero_iff_dvd _ n).mpr v.property.2.1, mul_zero]
  · intro w hw hw0 hd
    let b : Counts n := fun i => w (e i)
    have inv : w = fun i => b (e.symm i) := by funext i; simp [b]
    have hb : b ≤ v.val := fun i => by simpa [b,t] using hw (e i)
    have hb0 : b≠0 := by intro h; apply hw0; rw [inv, h]; rfl
    have hbd : n ∣ weight b := by
      have hz := (ZMod.natCast_zmod_eq_zero_iff_dvd _ n).mpr hd
      rw [inv, eweight] at hz
      exact (ZMod.natCast_zmod_eq_zero_iff_dvd _ n).mp ((u.isUnit.mul_right_eq_zero).mp hz)
    have he := v.property.2.2 b hb hb0 hbd
    rw [inv, he]

theorem qpos {n : ℕ} [NeZero n] (g : divisors n) : 0 < n/g.val := by
  have hg := Finset.mem_filter.mp g.property
  exact Nat.div_pos (Nat.le_of_dvd (NeZero.pos n) hg.2) (Finset.mem_Icc.mp hg.1).1

theorem qdiv {n : ℕ} (g : divisors n) : n/g.val ∣ n :=
  Nat.div_dvd_of_dvd (Finset.mem_filter.mp g.property).2

def enumeration {n : ℕ} [NeZero n] (g : divisors n) :
    Fin (Nat.totient (n/g.val)) ≃ (ZMod (n/g.val))ˣ := by
  letI : NeZero (n/g.val) := ⟨(qpos g).ne'⟩
  exact (Fintype.equivFinOfCardEq (ZMod.card_units_eq_totient (n/g.val))).symm

def liftUnit {n : ℕ} [NeZero n] (g : divisors n) (i : Fin (Nat.totient (n/g.val))) :
    (ZMod n)ˣ :=
  Classical.choose (ZMod.unitsMap_surjective (qdiv g) (enumeration g i))

theorem lift_spec {n : ℕ} [NeZero n] (g : divisors n) (i : Fin (Nat.totient (n/g.val))) :
    ZMod.unitsMap (qdiv g) (liftUnit g i) = enumeration g i :=
  Classical.choose_spec (ZMod.unitsMap_surjective (qdiv g) (enumeration g i))

/-- The canonical local vector is written back in the original set of residues
using a lift of the unit in the quotient. -/
def forget {n : ℕ} [NeZero n] (r : Record n) : Atom n :=
  orient (liftUnit r.1 r.2.1) r.2.2.2.val

noncomputable def missing {A B : Type*} [Finite B] (f : A → B) : ℕ :=
  Nat.card {b : B // ¬∃ a, f a = b}

noncomputable def excess {A B : Type*} [Finite B] (f : A → B) : ℕ := by
  classical
  letI := Fintype.ofFinite B
  exact ∑ b : B, (Nat.card {a : A // f a=b} - 1)

theorem incidence_balance {A B : Type*} [Finite A] [Finite B] (f : A → B) :
    Nat.card B + excess f = Nat.card A + missing f := by
  classical
  letI := Fintype.ofFinite B
  have pre (b : B) : Nat.card {a : A // f a = b}=0 ↔ ¬∃ a, f a=b := by
    constructor
    · rintro hz ⟨a,ha⟩
      letI : Nonempty {a : A // f a=b} := ⟨⟨a,ha⟩⟩
      exact Nat.card_pos.ne' hz
    · intro h
      letI : IsEmpty {a : A // f a=b} := ⟨fun a => h ⟨a.val,a.property⟩⟩
      exact Nat.card_of_isEmpty
  have countA : Nat.card A = ∑ b : B, Nat.card {a : A // f a = b} := by
    rw [← Nat.card_sigma, Nat.card_congr (Equiv.sigmaFiberEquiv f)]
  have countMissing : missing f = ∑ b : B, if ¬∃ a, f a=b then 1 else 0 := by
    simp [missing, Nat.card_eq_fintype_card, Finset.sum_boole, Fintype.card_subtype]
  rw [countA,countMissing]
  change Nat.card B + (∑ b : B, (Nat.card {a : A // f a=b} - 1)) = _
  rw [Nat.card_eq_fintype_card, Fintype.card_eq_sum_ones, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro b _
  by_cases h : ∃ a, f a=b
  · have hh : Nat.card {a : A // f a=b} ≠ 0 := by simpa [pre] using h
    simp [h]; omega
  · simp [h, (pre b).mpr h]

/-- Distinct regular records use distinct represented atoms. Only irregular
records can contribute to the total excess incidence count. -/
theorem excess_le_irregular {A B : Type*} [Finite A] [Finite B] (f : A → B)
    (good : A → Prop) (unique : Function.Injective (fun r : {a // good a} => f r.val)) :
    excess f ≤ Nat.card {a // ¬good a} := by
  classical
  let ψ : {a // good a} ⊕ {b : B // ¬∃ a, f a=b} → B :=
    Sum.elim (fun a => f a.val) Subtype.val
  have hp : Function.Injective ψ := by
    intro x y e
    cases x with
    | inl a =>
      cases y with
      | inl a' => exact congrArg Sum.inl (unique e)
      | inr b => exact False.elim (b.property ⟨a.val,e⟩)
    | inr b =>
      cases y with
      | inl a => exact False.elim (b.property ⟨a.val,e.symm⟩)
      | inr b' => exact congrArg Sum.inr (Subtype.ext e)
  have hcard := Nat.card_le_card_of_injective ψ hp
  rw [Nat.card_sum] at hcard
  have cut := Nat.card_congr (Equiv.sumCompl good)
  rw [Nat.card_sum] at cut
  have balance := incidence_balance f
  unfold missing at balance
  omega

/-- Count uncovered atoms and surplus records separately, before possible cancellation. -/
def exceptional (n : ℕ) : ℝ := if h : n=0 then 0 else
  letI : NeZero n := ⟨h⟩
  (missing (@forget n _) : ℝ) + excess (@forget n _)

theorem signed_discrepancy {n : ℕ} [NeZero n] :
    actual n-total localRow n = (missing (@forget n _):ℝ) - excess (@forget n _) := by
  have h : (actual n:ℝ) + excess (@forget n _) =
      (Nat.card (Record n):ℝ) + missing (@forget n _) := by
    change (↑(Nat.card (Atom n)):ℝ) + _ = _
    exact_mod_cast incidence_balance (@forget n _)
  rw [count] at h
  linarith

theorem discrepancy_le {n : ℕ} (hn : 0<n) :
    |actual n - total localRow n| ≤ exceptional n := by
  letI : NeZero n := ⟨hn.ne'⟩
  let f := @forget n _
  have ha := signed_discrepancy (n := n)
  change actual n-total localRow n=(missing f:ℝ)-excess f at ha
  simp only [exceptional, dif_neg hn.ne']
  rw [abs_le]
  have hm : 0 ≤ (missing f:ℝ) := by positivity
  have he : 0 ≤ (excess f:ℝ) := by positivity
  change -(↑(missing f) + ↑(excess f)) ≤ actual n-total localRow n ∧
    actual n-total localRow n ≤ ↑(missing f) + ↑(excess f)
  constructor <;> linarith

theorem localization_of_exceptional (h : exceptional =O[atTop] remainderScale) :
    (fun n => actual n-total localRow n) =O[atTop] remainderScale := by
  apply IsBigO.trans _ h
  apply isBigO_iff.mpr
  refine ⟨1,?_⟩
  filter_upwards [eventually_ge_atTop (1:ℕ)] with n hn
  simpa only [Real.norm_eq_abs, one_mul] using
    (discrepancy_le hn).trans (le_abs_self _)

end
end Records
end A002956
