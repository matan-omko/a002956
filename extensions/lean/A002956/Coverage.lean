import A002956.Collisions

namespace A002956.Records
noncomputable section
variable {n : ℕ} [NeZero n]

theorem orient_inv (u : (ZMod n)ˣ) (a : Atom n) :
    orient u (orient u⁻¹ a) = a := by
  apply Subtype.ext
  funext i
  have hh := orient_pull u (orient u⁻¹ a) (eunit u⁻¹ i)
  rw [emul,mul_inv_cancel,eone,orient_pull] at hh
  exact hh

theorem reorient {q : ℕ} (hd : q ∣ n) {u v : (ZMod n)ˣ}
    (hu : ZMod.unitsMap hd u = ZMod.unitsMap hd v) (a : Atom n) (f : ℤ → ℤ) :
    (∑ i, f (rep q i.val) * ((orient u a).val i : ℤ)) =
    ∑ i, f (rep q i.val) * ((orient v a).val i : ℤ) := by
  rw [← Equiv.sum_comp (eunit u) (fun i => f (rep q i.val) * ((orient u a).val i:ℤ)),
    ← Equiv.sum_comp (eunit v) (fun i => f (rep q i.val) * ((orient v a).val i:ℤ))]
  apply Finset.sum_congr rfl
  intro i _
  have h : (eunit u i).val % q = (eunit v i).val % q := by
    rw [← ZMod.natCast_eq_natCast_iff',eunit_mod hd,eunit_mod hd,hu]
  rw [orient_pull,orient_pull,rep_eq_centered,rep_eq_centered,h]

/-- Test the atom using any unit of the original cyclic group. -/
def Covered (a : Atom n) : Prop :=
  ∃ g : divisors n, ∃ u : (ZMod n)ˣ,
    signedTotal (n/g.val) (orient u a).val = (n/g.val:ℕ) ∧
    negativeMass (n/g.val) (orient u a).val ≤ (maxDefect g.val:ℤ)

theorem covered_iff (a : Atom n) : Covered a ↔ ∃ r : Record n, forget r = a := by
  constructor
  · rintro ⟨g,u,hs,hb⟩
    let i := (enumeration g).symm (ZMod.unitsMap (qdiv g) u⁻¹)
    let v := (liftUnit g i)⁻¹
    have hu : ZMod.unitsMap (qdiv g) v = ZMod.unitsMap (qdiv g) u := by
      simp only [v,map_inv,lift_spec,i,Equiv.apply_symm_apply,inv_inv]
    let y := orient v a
    have ht : signedTotal (n/g.val) y.val=(n/g.val:ℕ) :=
      (reorient (qdiv g) hu a id).trans hs
    have hm : negativeMass (n/g.val) y.val≤(maxDefect g.val:ℤ) :=
      (reorient (qdiv g) hu a (fun z => max 0 (-z))).trans_le hb
    have hp : 0 ≤ negativeMass (n/g.val) y.val := by
      unfold negativeMass
      exact Finset.sum_nonneg fun i _ => mul_nonneg (le_max_left _ _) (by positivity)
    let b : Fin (maxDefect g.val+1) := ⟨(negativeMass (n/g.val) y.val).toNat,by omega⟩
    have he : negativeMass (n/g.val) y.val = (b.val:ℤ) := (Int.toNat_of_nonneg hp).symm
    exact ⟨⟨g,i,b,y,ht,he⟩,orient_inv (liftUnit g i) a⟩
  · rintro ⟨⟨g,i,b,y⟩,rfl⟩
    refine ⟨g,(liftUnit g i)⁻¹,?_⟩
    change signedTotal _ (orient _ (orient (liftUnit g i) y.val)).val = _ ∧
      negativeMass _ (orient _ (orient (liftUnit g i) y.val)).val ≤ _
    have hh : orient (liftUnit g i)⁻¹ (orient (liftUnit g i) y.val) = y.val := by
      simpa only [inv_inv] using orient_inv (liftUnit g i)⁻¹ y.val
    rw [hh,y.property.2]
    exact ⟨y.property.1,by exact_mod_cast Nat.le_of_lt_succ b.isLt⟩

theorem missed_eq : missing (@forget n _) = Nat.card {a : Atom n // ¬Covered a} := by
  simp only [missing,covered_iff]

/-- A two-sided count of the actual discrepancy using only tests on individual
atoms and on individual canonical multiplicity vectors. -/
theorem discrepancy_bounds (J H C : ℕ) :
    -(irregular J H C n : ℝ) ≤ actual n - total localRow n ∧
    actual n - total localRow n ≤ (Nat.card {a : Atom n // ¬Covered a} : ℝ) := by
  rw [signed_discrepancy,missed_eq]
  have hi : (excess (@forget n _):ℝ) ≤ (irregular J H C n:ℝ) :=
    by exact_mod_cast (excess_bound (n:=n) J H C)
  constructor
  · linarith [Nat.cast_nonneg (α:=ℝ) (Nat.card {a : Atom n // ¬Covered a})]
  · exact sub_le_self _ (by positivity)

end
end A002956.Records
