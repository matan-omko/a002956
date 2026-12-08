import WideWeights

/-! Injectivity of the actual record map at the new window size. -/
namespace A002956.Wide
noncomputable section
open Records Finset
variable {n : ℕ} [NeZero n]

theorem same_divisor {K h C : ℕ → ℕ} {r s : Deep.Omitted 0 K n}
    (hr : good h C r) (hs : good h C s)
    (e : Deep.projectOmitted r = Deep.projectOmitted s) : r.1 = s.1 := by
  have er := Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors r.1.property)
  have es := Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors s.1.property)
  have hq := Nat.dvd_antisymm
    (period_dvd (full_div s.1) (full_div r.1) es.symm hs hr e.symm)
    (period_dvd (full_div r.1) (full_div s.1) er.symm hr hs e)
  have hp : 0 < n / s.1.val := Nat.div_pos
    (Nat.le_of_dvd (NeZero.pos n) (Nat.dvd_of_mem_divisors s.1.property))
    (Nat.pos_of_mem_divisors s.1.property)
  rw [hq] at er
  exact Subtype.ext (Nat.eq_of_mul_eq_mul_right hp (er.trans es.symm))

theorem regular_injective (K h C : ℕ → ℕ) :
    Function.Injective (fun r : {r : Deep.Omitted 0 K n // good h C r} =>
      Deep.projectOmitted r.val) := by
  rintro ⟨⟨g,u,b,a⟩,hr⟩ ⟨⟨g',v,b',a'⟩,ht⟩ he
  have hg : g=g' := same_divisor hr ht he
  subst g'
  change orient (fullLift g u) a.val = orient (fullLift g v) a'.val at he
  have hu := same_unit (full_div g) (Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors g.property)).symm
    hr ht a.property.1 a'.property.1 he
  rw [fullLift_spec,fullLift_spec] at hu
  have hv := (unitIndex g).injective hu
  subst v
  have ha := orient_injective _ he
  have hb : b=b' := by
    apply Subtype.ext
    have e := a.property.2
    rw [ha,a'.property.2] at e
    exact_mod_cast e.symm
  subst b'
  have hh := Subtype.ext ha
  subst a'
  rfl
end
end A002956.Wide
