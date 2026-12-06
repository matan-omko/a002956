import A002956.Enumeration
import A002956.PrimePivot
import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.NumberTheory.LegendreSymbol.Basic

namespace A002956.Rounding
open Records
noncomputable section
variable {p : ℕ} [Fact p.Prime]

private theorem rotate (u v : (ZMod p)ˣ) (A : Atom p) :
    orient u (orient v A) = orient (u*v) A := by
  apply Subtype.ext
  funext i
  obtain ⟨j,rfl⟩ := (eunit (u*v)).surjective i
  rw [orient_pull,← emul,orient_pull,orient_pull]

private theorem identity (A : Atom p) : orient 1 A = A := by
  apply Subtype.ext
  funext i
  simpa only [eone] using orient_pull 1 A i

private def zeroAtom (p : ℕ) [Fact p.Prime] : Atom p :=
  ⟨_,zero_residue_atom (NeZero.pos p)⟩

private theorem at_zero {A : Atom p} (h : A.val 0 ≠ 0) : A = zeroAtom p := by
  apply Subtype.ext
  symm
  apply A.property.2.2 _ _ (zeroAtom p).property.1 (zeroAtom p).property.2.1
  intro i
  change (Pi.single (0 : Fin p) 1 : Counts p) i ≤ _
  by_cases hi : i = 0
  · subst i; simpa using Nat.one_le_iff_ne_zero.mpr h
  · simp [Pi.single_eq_of_ne hi]

private theorem fixed_zero (u : (ZMod p)ˣ) : orient u (zeroAtom p) = zeroAtom p := by
  have h : eunit u 0 = 0 := by
    apply (ZMod.finEquiv p).injective
    rw [← nat_eq_finEquiv,eunit_apply]
    simp
  apply at_zero
  have ht := orient_pull u (zeroAtom p) 0
  rw [h] at ht
  rw [ht]
  change (Pi.single (0 : Fin p) 1 : Counts p) 0 ≠ 0
  simp

/-- An occupied nonzero label in a fixed atom would force a proper opposite pair. -/
private theorem unique_fixed (hp : 2 < p) (u : (ZMod p)ˣ) (hu : u.val*u.val = -1)
    (A : Atom p) (ha : orient u A = A) : A = zeroAtom p := by
  by_cases hz : A.val 0 ≠ 0
  · exact at_zero hz
  obtain ⟨i,hi⟩ : ∃ i, A.val i ≠ 0 := by
    by_contra! h
    exact A.property.1 (funext h)
  have hn : (i.val : ZMod p) ≠ 0 := by
    intro e
    have h : i = 0 := Fin.ext (by simpa only [ZMod.val_natCast_of_lt i.isLt,ZMod.val_zero,
      Fin.val_zero] using congrArg ZMod.val e)
    exact hz (h ▸ hi)
  let j := eunit u i
  let k := eunit u j
  have hk : (k.val : ZMod p) = -(i.val : ZMod p) := by
    dsimp [k,j]
    rw [eunit_apply,eunit_apply,←mul_assoc,hu,neg_one_mul]
  have hki : k ≠ i := by
    intro e
    rw [e] at hk
    have htwo : (2 : ZMod p) ≠ 0 := by
      exact_mod_cast (mt (ZMod.natCast_zmod_eq_zero_iff_dvd 2 p).mp
        (Nat.not_dvd_of_pos_of_lt (by decide) hp))
    exact (mul_ne_zero htwo hn) (by rw [two_mul,← neg_eq_iff_add_eq_zero]; exact hk.symm)
  have hji : j ≠ i := fun h => hki (show eunit u j = i by rw [h]; exact h)
  have hkj : k ≠ j := fun h => hji ((eunit u).injective h)
  have he (t : Fin p) : A.val (eunit u t) = A.val t := by
    simpa only [ha] using orient_pull u A t
  have hj : A.val j ≠ 0 := by rwa [show j = eunit u i from rfl,he]
  have hkn : A.val k ≠ 0 := by rwa [show k = eunit u j from rfl,he]
  have hw : oneCopy i + oneCopy k ≤ A.val := by
    intro t
    by_cases ti : t = i
    · subst t; simpa [oneCopy,Pi.single_eq_of_ne hki.symm] using Nat.one_le_iff_ne_zero.mpr hi
    by_cases tk : t = k
    · subst t; simpa [oneCopy,Pi.single_eq_of_ne hki] using Nat.one_le_iff_ne_zero.mpr hkn
    simp [oneCopy,Pi.single_eq_of_ne ti,Pi.single_eq_of_ne tk]
  have hnz : oneCopy i + oneCopy k ≠ 0 := by
    intro h
    simpa [oneCopy,Pi.single_eq_of_ne hki.symm] using congrFun h i
  have hd : p ∣ weight (oneCopy i + oneCopy k) := by
    rw [weight_add,weight_oneCopy,weight_oneCopy,← ZMod.natCast_zmod_eq_zero_iff_dvd,
      Nat.cast_add,hk,add_neg_cancel]
  have h := congrFun (A.property.2.2 _ hw hnz hd) j
  exact (hj (by simpa [oneCopy,Pi.single_eq_of_ne hji,Pi.single_eq_of_ne hkj.symm] using
    h.symm)).elim

theorem odd (hp : 2 < p) (hm : p % 4 = 1) : a p % 2 = 1 := by
  classical
  obtain ⟨x,hx⟩ := (ZMod.exists_sq_eq_neg_one_iff (p:=p)).mpr (by omega)
  have hnx : x ≠ 0 := by intro h; simp [h] at hx
  let u := Units.mk0 x hnx
  have hu : u.val*u.val = -1 := hx.symm
  have hu4 : u*u*(u*u) = 1 := by
    apply Units.ext
    simp only [Units.val_mul,hu,neg_mul_neg,one_mul,Units.val_one]
  let f : Function.End (Atom p) := orient u
  have hf : f ^ (2 ^ 2 : ℕ) = 1 := by
    funext A
    change orient u (orient u (orient u (orient u A))) = A
    rw [rotate u u,rotate u u,rotate,hu4,identity]
  letI := Fintype.ofFinite (Atom p)
  letI : Unique (Function.fixedPoints f) :=
    { default := ⟨zeroAtom p,fixed_zero u⟩
      uniq := fun A => Subtype.ext (unique_fixed hp u hu A.val A.property) }
  have h := Equiv.Perm.card_fixedPoints_modEq (p:=2) (n:=2) hf
  rw [Fintype.card_unique (α:=↥(Function.fixedPoints f)),← Nat.card_eq_fintype_card] at h
  exact h

theorem unbounded (N : ℕ) : ∃ p > N, p.Prime ∧ p % 4 = 1 := by
  let t := (N+2).factorial
  let p := (t*t+1).minFac
  have ht : 0<t := Nat.factorial_pos _
  have hp : p.Prime := Nat.minFac_prime (by nlinarith)
  have hd : p ∣ t*t+1 := Nat.minFac_dvd _
  have hgt : N+2 < p := by
    by_contra! h
    have hh : p ∣ t := Nat.dvd_factorial hp.pos h
    exact hp.not_dvd_one ((Nat.dvd_add_iff_right (dvd_mul_of_dvd_left hh t)).mpr hd)
  letI : Fact p.Prime := ⟨hp⟩
  have h := (ZMod.natCast_zmod_eq_zero_iff_dvd _ p).mpr hd
  rw [Nat.cast_add,Nat.cast_mul,Nat.cast_one] at h
  have h4 := (ZMod.exists_sq_eq_neg_one_iff (p:=p)).mp
    ⟨(t:ZMod p),(eq_neg_of_add_eq_zero_left h).symm⟩
  have := hp.eq_two_or_odd
  exact ⟨p,by omega,hp,by omega⟩

end
end A002956.Rounding
