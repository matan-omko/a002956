import A002956.Coverage
import A002956.Seed

namespace A002956.Records
noncomputable section
open Finset
variable {n : ℕ}

abbrev Occ (a : Atom n) := Σ i : Fin n, Fin (a.val i)
def label (a : Atom n) (i : Occ a) : ZMod n := (i.1.val : ZMod n)
def wt (q : ℕ) (a : Atom n) (i : Occ a) : ℤ := rep q i.1.val

theorem occurrence_sum (a : Atom n) (f : Fin n → ℤ) :
    (∑ i : Occ a, f i.1) = ∑ j : Fin n, f j * (a.val j : ℤ) := by
  simp [Fintype.sum_sigma,mul_comm]

def mult (a : Atom n) (U : Finset (Occ a)) : Counts n :=
  ∑ i ∈ U, Pi.single i.1 1

theorem mult_univ (a : Atom n) : mult a univ = a.val := by
  funext j
  unfold mult
  rw [Finset.sum_apply,Fintype.sum_sigma]
  simp [Pi.single_apply,mul_ite]

theorem mult_zero (a : Atom n) (U : Finset (Occ a)) : mult a U = 0 → U = ∅ := by
  intro h
  apply eq_empty_of_forall_not_mem
  intro i hi
  have hh := single_le_sum (s := U) (f := fun j : Occ a => (Pi.single j.1 1 : Counts n) i.1)
    (fun _ _ => Nat.zero_le _) hi
  rw [← Finset.sum_apply] at hh
  change (Pi.single i.1 1 : Counts n) i.1 ≤ mult a U i.1 at hh
  simp [h] at hh

theorem mult_weight (a : Atom n) (U : Finset (Occ a)) :
    (weight (mult a U) : ZMod n) = ∑ i ∈ U, label a i := by
  classical
  induction U using Finset.induction_on with
  | empty => simp [weight,mult]
  | insert i U hi ih =>
    have e : mult a (insert i U) = Pi.single i.1 1 + mult a U := Finset.sum_insert hi
    rw [e,weight_add,Nat.cast_add,weight_single,mul_one,ih,Finset.sum_insert hi]
    rfl

theorem occurrence_minimal (a : Atom n) (U : Finset (Occ a))
    (hz : (∑ i ∈ U, label a i)=0) : U=∅ ∨ U=univ := by
  classical
  have add : mult a (univ \ U) + mult a U = a.val := by
    unfold mult
    rw [Finset.sum_sdiff (Finset.subset_univ U)]
    exact mult_univ a
  by_cases h : mult a U = 0
  · exact .inl (mult_zero a U h)
  have sub : mult a U ≤ a.val := by
    intro i
    have e := congrFun add i
    simp only [Pi.add_apply] at e
    exact le_trans (Nat.le_add_left _ _) e.le
  have eq := a.property.2.2 _ sub h ((ZMod.natCast_zmod_eq_zero_iff_dvd _ n).mp
    ((mult_weight a U).trans hz))
  rw [eq] at add
  have empty := mult_zero a (univ \ U) (add_right_cancel (add.trans (zero_add _).symm))
  exact .inr (Finset.Subset.antisymm (subset_univ _) (sdiff_eq_empty_iff_subset.mp empty))

theorem centered {q : ℕ} (hq : 0<q) (j : ℕ) : 2*|rep q j| ≤ (q:ℤ) := by
  have h := Nat.mod_lt j hq
  rw [rep_eq_centered]
  rw [abs_eq_max_neg]
  split <;> omega

theorem label_proj {q : ℕ} (hd : q∣n) (a : Atom n) (i : Occ a) :
    (ZMod.castHom hd (ZMod q)).toAddMonoidHom (label a i) = (wt q a i : ZMod q) := by
  change ZMod.castHom hd (ZMod q) (i.1.val:ZMod n) = (rep q i.1.val : ZMod q)
  rw [map_natCast,rep_mod]

theorem occurrence_total (a : Atom n) : ∑ i, label a i = 0 := by
  rw [← mult_weight,mult_univ]
  exact (ZMod.natCast_zmod_eq_zero_iff_dvd _ n).mpr a.property.2.1

/-- A positive submultiset with an interval of complete fibers in the quotient.
The integer s is the mass of that submultiset. -/
def HasCore {q : ℕ} (hd : q ∣ n) (a : Atom n) (K : ℤ) : Prop :=
  ∃ (B : Finset (Occ a)) (s : ℤ), 0<K ∧ s≤q ∧ 3*K≤s ∧ 2*((q:ℤ)-s+K)≤q-K ∧
    (∀ i∈B, 0≤wt q a i) ∧ (∑ i∈B, wt q a i)=s ∧
    Layers.Covers B (wt q a) (label a) (ZMod.castHom hd (ZMod q)).toAddMonoidHom K (s-K)

theorem core_local {q : ℕ} {hd : q ∣ n} {a : Atom n} {K : ℤ} (core : HasCore hd a K) :
    signedTotal q a.val = (q:ℤ) ∧ negativeMass q a.val < K := by
  classical
  obtain ⟨B,s,hK,hs,width,room,pos,sumB,band⟩ := core
  let w := wt q a
  let rest := univ \ B
  let P := rest.filter (fun i => 0≤w i)
  let N := rest.filter (fun i => ¬0≤w i)
  have splitSum (f : Occ a → ℤ) : (∑ i, f i) = (∑ i∈B, f i)+(∑ i∈P, f i)+∑ i∈N, f i := by
    have h := sum_sdiff (subset_univ B) (f:=f)
    have t : (∑ i∈P, f i)+(∑ i∈N, f i)=∑ i∈rest, f i :=
      sum_filter_add_sum_filter_not rest (fun i => 0≤w i) f
    rw [add_assoc,t,add_comm]
    exact h.symm
  have apart : Disjoint rest B := Finset.disjoint_left.mpr (fun _ hi => (mem_sdiff.mp hi).2)
  have cap (i : Occ a) : 2*|w i|≤(q:ℤ) := centered (by omega : 0<q) i.1.val
  have cp (i : Occ a) (hi : i∈P) : 0 ≤ w i ∧ w i ≤ q-K := by
    have hp : 0≤w i := (mem_filter.mp hi).2
    have hh := cap i
    exact ⟨hp, by linarith [le_abs_self (w i)]⟩
  have cn (i : Occ a) (hi : i∈N) : 0 ≤ -w i ∧ -w i ≤ s-K := by
    have hp : ¬0≤w i := (mem_filter.mp hi).2
    have hh := cap i
    constructor <;> linarith [neg_le_abs (w i)]
  have decomp : (∑ i, w i) = s+(∑ i∈P, w i)+∑ i∈N, w i := by
    rw [splitSum w]
    change (∑ i∈B, wt q a i) + _ + _ = _
    rw [sumB]
  have hh := Restoration.full_core_forces_local B P N (label a) w
    (ZMod.castHom hd (ZMod q)).toAddMonoidHom hK hs width room sumB
    (apart.mono_left (filter_subset _ _)) (apart.mono_left (filter_subset _ _))
    cp cn (label_proj hd a) (occurrence_total a) decomp (occurrence_minimal a) band
  constructor
  · exact (occurrence_sum a (fun j => rep q j.val)).symm.trans hh.2
  · have hx : negativeMass q a.val = ∑ i, max 0 (-w i) :=
      (occurrence_sum a (fun j => max 0 (-rep q j.val))).symm
    have zeroB : ∑ i∈B, max 0 (-w i) = 0 :=
      sum_eq_zero fun i hi => max_eq_left (neg_nonpos.mpr (pos i hi))
    have zeroP : ∑ i∈P, max 0 (-w i) = 0 :=
      sum_eq_zero fun i hi => max_eq_left (neg_nonpos.mpr (cp i hi).1)
    have negN : (∑ i∈N, max 0 (-w i)) = ∑ i∈N, -w i :=
      sum_congr rfl (fun i hi => max_eq_right (cn i hi).1)
    rw [hx,splitSum,zeroB,zeroP,negN,zero_add,zero_add]
    exact hh.1

end
end A002956.Records
