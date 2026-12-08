import A002956.Records
import A002956.Orientation

namespace A002956.Records
noncomputable section

variable {n : ℕ} [NeZero n]

theorem eunit_apply (u : (ZMod n)ˣ) (i : Fin n) :
    ((eunit u i).val : ZMod n) = u.val * (i.val : ZMod n) := by
  rw [nat_eq_finEquiv,nat_eq_finEquiv]
  exact (ZMod.finEquiv n).apply_symm_apply _

theorem eunit_mod {q : ℕ} (hd : q ∣ n) (u : (ZMod n)ˣ) (i : Fin n) :
    ((eunit u i).val : ZMod q) = (ZMod.unitsMap hd u).val * (i.val : ZMod q) := by
  have hh := congrArg (ZMod.castHom hd (ZMod q)) (eunit_apply u i)
  rw [map_mul,map_natCast,map_natCast] at hh
  exact hh

theorem emul (u v : (ZMod n)ˣ) (i : Fin n) :
    eunit u (eunit v i) = eunit (u*v) i := by
  apply (ZMod.finEquiv n).injective
  rw [← nat_eq_finEquiv,← nat_eq_finEquiv,eunit_apply,eunit_apply,eunit_apply,
    Units.val_mul,mul_assoc]

theorem eone (i : Fin n) : eunit 1 i = i := by
  apply (ZMod.finEquiv n).injective
  rw [← nat_eq_finEquiv,← nat_eq_finEquiv,eunit_apply,Units.val_one,one_mul]

theorem orient_pull (u : (ZMod n)ˣ) (a : Atom n) (i : Fin n) :
    (orient u a).val (eunit u i) = a.val i := by
  change a.val ((eunit u).symm (eunit u i)) = _
  rw [Equiv.symm_apply_apply]

theorem transfer {u v : (ZMod n)ˣ} {a b : Atom n} (he : orient u a = orient v b)
    (i : Fin n) : b.val (eunit (v⁻¹*u) i) = a.val i := by
  rw [← orient_pull v b, emul, mul_inv_cancel_left, ← he,orient_pull]

theorem rep_mod (q i : ℕ) : (rep q i : ZMod q) = (i : ZMod q) := by
  simp [rep]

/-- The two local vectors have the same multiplicities after the change of units.
If an occupied pair is a period q apart and all occupied target weights have
absolute value at most C, then q' divides q whenever 2gC < q' and gq = n. -/
theorem pair_period {q q' g C : ℕ} (hd : q' ∣ n) (period : g*q=n)
    (hg : 0<g) (small : 2*g*C<q') (u : (ZMod n)ˣ) (i j : Fin n)
    (step : j.val=i.val+q)
    (ci : |rep q' (eunit u i).val| ≤ (C:ℤ))
    (cj : |rep q' (eunit u j).val| ≤ (C:ℤ)) : q' ∣ q := by
  let z := rep q' (eunit u j).val - rep q' (eunit u i).val
  have hz : (z : ZMod q') = (ZMod.unitsMap hd u).val * (q:ZMod q') := by
    simp only [z,Int.cast_sub,rep_mod,eunit_mod hd,step,Nat.cast_add,mul_add]
    abel
  have round : ((g:ℤ)*z : ℤ) ≡ 0 [ZMOD (q':ℤ)] := by
    rw [← ZMod.intCast_eq_intCast_iff,Int.cast_mul,Int.cast_natCast,Int.cast_zero,hz,
      mul_left_comm, ← Nat.cast_mul,period,(ZMod.natCast_zmod_eq_zero_iff_dvd n q').mpr hd,mul_zero]
  have hbound : |z|≤2*(C:ℤ) := by
    dsimp [z]
    linarith [abs_sub (rep q' (eunit u j).val) (rep q' (eunit u i).val)]
  have same := Orientation.lift_unique round (by
    rw [zero_sub,abs_neg,abs_mul, abs_of_nonneg (by positivity : (0:ℤ)≤g)]
    have hh : 2*(g:ℤ)*C<q' := by exact_mod_cast small
    nlinarith [mul_le_mul_of_nonneg_left hbound (show (0:ℤ)≤g by positivity)])
  have hzero := (mul_eq_zero.mp same).resolve_left (by positivity)
  rw [hzero,Int.cast_zero] at hz
  exact (ZMod.natCast_zmod_eq_zero_iff_dvd q q').mp
    ((ZMod.unitsMap hd u).isUnit.mul_right_eq_zero.mp hz.symm)

/-- A certificate expressed entirely in the canonical multiplicities.
The parameters may depend on n. For nontrivial kernels only one pair of
occupied lifts at separation q is required. -/
structure RegularAt (g q J H C : ℕ) (m : Counts n) : Prop where
  height : 1 ≤ H
  range : 18*C < q
  product : 4*C*C < H*q
  cap : ∀ i, m i ≠ 0 → |rep q i.val| ≤ (C:ℤ)
  dense : ∃ W : Finset ℕ, W ⊆ Finset.Icc 1 J ∧ J+H < 2*W.card ∧
    ∀ j ∈ W, ∃ i : Fin n, m i ≠ 0 ∧ rep q i.val = j
  pair : 1 < g → ∃ i j : Fin n, m i ≠ 0 ∧ m j ≠ 0 ∧ j.val = i.val + q

def Regular (J H C : ℕ) (r : Record n) :=
  RegularAt r.1.val (n/r.1.val) J H C r.2.2.2.val.val

theorem period_le {J H C : ℕ} {r t : Record n} (hr : Regular J H C r)
    (ht : Regular J H C t) (e : forget r = forget t) : n/t.1.val ≤ n/r.1.val := by
  by_cases h : 1 < r.1.val
  · obtain ⟨i,j,hi,hj,step⟩ := hr.pair h
    have tr := transfer (u := liftUnit r.1 r.2.1) (v := liftUnit t.1 t.2.1)
      (a := r.2.2.2.val) (b := t.2.2.2.val) e
    have hg := Finset.mem_Icc.mp (Finset.mem_filter.mp r.1.property).1
    have size : 2*r.1.val*C < n/t.1.val :=
      lt_of_le_of_lt (Nat.mul_le_mul_right C (by omega : 2*r.1.val ≤ 18)) ht.range
    have hp := pair_period (qdiv t.1) (Nat.mul_div_cancel' (Finset.mem_filter.mp r.1.property).2)
      hg.1 size ((liftUnit t.1 t.2.1)⁻¹*liftUnit r.1 r.2.1) i j step
      (ht.cap _ (by rw [tr]; exact hi)) (ht.cap _ (by rw [tr]; exact hj))
    exact Nat.le_of_dvd (qpos r.1) hp
  · have hg := (Finset.mem_Icc.mp (Finset.mem_filter.mp r.1.property).1).1
    rw [show r.1.val=1 by omega,Nat.div_one]
    exact Nat.div_le_self _ _

theorem same_divisor {J H C : ℕ} {r t : Record n} (hr : Regular J H C r)
    (ht : Regular J H C t) (e : forget r = forget t) : r.1 = t.1 := by
  have hq := le_antisymm (period_le ht hr e.symm) (period_le hr ht e)
  have a := Nat.mul_div_cancel' (Finset.mem_filter.mp r.1.property).2
  have b := Nat.mul_div_cancel' (Finset.mem_filter.mp t.1.property).2
  rw [hq] at a
  exact Subtype.ext (Nat.eq_of_mul_eq_mul_right (qpos t.1) (a.trans b.symm))

theorem same_unit {g q J H C : ℕ} (hd : q ∣ n) {u v : (ZMod n)ˣ} {a b : Atom n}
    (ha : RegularAt g q J H C a.val) (hb : RegularAt g q J H C b.val)
    (ma : signedTotal q a.val=q) (mb : signedTotal q b.val=q)
    (e : orient u a = orient v b) : ZMod.unitsMap hd u = ZMod.unitsMap hd v := by
  let z := v⁻¹*u
  let y := ZMod.unitsMap hd z
  let E := eunit z
  let s (i : Fin n) := rep q i.val
  let t (i : Fin n) := rep q (E i).val
  have qbig := ha.range
  have qpos : 0<q := by omega
  letI : NeZero q := ⟨qpos.ne'⟩
  have act (i : Fin n) : t i ≡ (y.val.val:ℤ) * s i [ZMOD (q:ℤ)] := by
    rw [← ZMod.intCast_eq_intCast_iff,Int.cast_mul,Int.cast_natCast,ZMod.natCast_zmod_val]
    dsimp only [s,t,E]
    rw [rep_mod,rep_mod,eunit_mod hd]
  have tr (i : Fin n) : b.val (E i) = a.val i := transfer e i
  have cap (i : Fin n) (hi : a.val i ≠ 0) : |t i| ≤ (C:ℤ) :=
    hb.cap (E i) (by rw [tr]; exact hi)
  have mass : (∑ i, t i*(a.val i:ℤ)) = q := by
    unfold signedTotal at mb
    rw [← Equiv.sum_comp E (fun i => rep q i.val * (b.val i:ℤ))] at mb
    simpa only [tr] using mb
  obtain ⟨W,hW,den,occ⟩ := ha.dense
  have modone := Orientation.same_kernel s t a.val (q:=(q:ℤ)) (R:=(C:ℤ))
      (u:=(y.val.val:ℤ)) ha.height (by omega) (by omega) W hW den
      (fun j hj => by
        obtain ⟨i,hi,hj⟩ := occ j hj
        exact ⟨t i, by simpa only [s,hj] using act i,cap i hi⟩)
      (fun i hi => by
        have hsize : 4*(C:ℤ)*C<(H:ℤ)*q := by exact_mod_cast ha.product
        exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (ha.cap i hi) (by positivity)) hsize)
      (fun i hi => by have hh := cap i hi; omega) act ma mass
  have hy : y = 1 := by
    apply Units.ext
    simpa only [Int.cast_natCast,ZMod.natCast_zmod_val,Int.cast_one,Units.val_one] using
      (ZMod.intCast_eq_intCast_iff _ _ q).mpr modone
  dsimp [y,z] at hy
  rw [map_mul,map_inv,inv_mul_eq_one] at hy
  exact hy.symm

theorem orient_injective (u : (ZMod n)ˣ) : Function.Injective (orient u) := by
  intro a b he
  exact Subtype.ext (funext fun i => by rw [← orient_pull u a, he, orient_pull])

/-- The actual record-to-atom map is injective on records satisfying the
finite regularity test. This includes the choices of lift and defect. -/
theorem regular_injective (J H C : ℕ) :
    Function.Injective (fun r : {r : Record n // Regular J H C r} => forget r.val) := by
  rintro ⟨⟨g,u,b,a⟩,hr⟩ ⟨⟨g',v,b',a'⟩,ht⟩ he
  have hg : g=g' := same_divisor hr ht he
  subst g'
  change orient (liftUnit g u) a.val = orient (liftUnit g v) a'.val at he
  have hu := same_unit (qdiv g) hr ht a.property.1 a'.property.1 he
  rw [lift_spec,lift_spec] at hu
  have hv := (enumeration g).injective hu
  subst v
  have ha := orient_injective _ he
  have hb : b=b' := by
    apply Fin.ext
    have e := a.property.2
    rw [ha,a'.property.2] at e
    exact_mod_cast e.symm
  subst b'
  have hh := Subtype.ext ha
  subst a'
  rfl

def irregular (J H C n : ℕ) : ℕ :=
  Nat.card {r : Record n // ¬Regular J H C r}

theorem excess_bound (J H C : ℕ) : excess (@forget n _) ≤ irregular J H C n :=
  excess_le_irregular _ (Regular J H C) (regular_injective J H C)

/-- Local coordinates suffice for counting failures, with the totient as
the exact orientation multiplicity. -/
theorem irregular_formula (J H C n : ℕ) :
    irregular J H C n = ∑ g : divisors n, (n/g.val).totient *
      ∑ b : Fin (maxDefect g.val+1),
        Nat.card {a : Local n (n/g.val) b.val //
          ¬RegularAt g.val (n/g.val) J H C a.val.val} := by
  let D := Σ g : divisors n, Fin (n/g.val).totient ×
    (Σ b : Fin (maxDefect g.val+1),
      {a : Local n (n/g.val) b.val // ¬RegularAt g.val (n/g.val) J H C a.val.val})
  let equiv : {r : Record n // ¬Regular J H C r} ≃ D := {
    toFun := fun r => ⟨r.val.1,r.val.2.1,r.val.2.2.1,r.val.2.2.2,r.property⟩
    invFun := fun r => ⟨⟨r.1,r.2.1,r.2.2.1,r.2.2.2.val⟩,r.2.2.2.property⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }
  unfold irregular
  rw [Nat.card_congr equiv]
  simp only [D,Nat.card_sigma,Nat.card_prod,Nat.card_eq_fintype_card (α := Fin _),Fintype.card_fin]

end
end A002956.Records
