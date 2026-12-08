import A002956.Basic

namespace A002956

/-- Integer correction to choose the representative in (-q/2,q/2], for q>0. -/
def turns (q i : ℕ) : ℕ := i / q + (if q < 2 * (i % q) then 1 else 0)
def rep (q i : ℕ) : ℤ := (i : ℤ) - (q : ℤ) * turns q i

theorem rep_eq_centered (q i : ℕ) :
    rep q i = (i % q : ℕ) - (if q < 2 * (i % q) then (q : ℤ) else 0) := by
  have h : (↑(i % q) : ℤ) + (q : ℤ) * (i / q : ℕ) = i := by
    exact_mod_cast Nat.mod_add_div i q
  unfold rep turns
  split <;> push_cast at * <;> linarith

def signedTotal {n : ℕ} (q : ℕ) (v : Counts n) : ℤ :=
  ∑ i, rep q i.val * v i

def negativeMass {n : ℕ} (q : ℕ) (v : Counts n) : ℤ :=
  ∑ i, max 0 (-rep q i.val) * v i

theorem signed_add {n q : ℕ} (u v : Counts n) :
    signedTotal q (u+v) = signedTotal q u + signedTotal q v := by
  simp [signedTotal, mul_add, Finset.sum_add_distrib]

theorem signed_eq_weight {n q : ℕ} (v : Counts n) :
    signedTotal q v = (weight v : ℤ) - q * ∑ i, (turns q i.val : ℤ) * v i := by
  unfold signedTotal weight rep
  push_cast
  simp [sub_mul, Finset.sum_sub_distrib, Finset.mul_sum, mul_assoc]

theorem dvd_signed {n q : ℕ} (hq : q ∣ n) {v : Counts n} (hv : n ∣ weight v) :
    (q : ℤ) ∣ signedTotal q v := by
  rw [signed_eq_weight]
  apply dvd_sub
  · exact_mod_cast dvd_trans hq hv
  · exact dvd_mul_right _ _

theorem negMass_bound {n q : ℕ} {v w : Counts n} (hw : w ≤ v) :
    -negativeMass q v ≤ signedTotal q w := by
  unfold negativeMass signedTotal
  rw [← Finset.sum_neg_distrib]
  apply Finset.sum_le_sum
  intro i _
  have hm : (w i : ℤ) ≤ v i := by exact_mod_cast hw i
  have h₁ := mul_le_mul_of_nonneg_left hm (le_max_left 0 (-rep q i.val))
  have h₂ := mul_le_mul_of_nonneg_right (le_max_right 0 (-rep q i.val))
    (show (0 : ℤ) ≤ w i by positivity)
  linarith

theorem split_multiple {q x y : ℤ} (hq : 0 < q) (hxy : x+y=q)
    (hx : -q < x) (hy : -q < y) (hd : q ∣ x) : x = 0 ∨ y = 0 := by
  obtain ⟨k, hk⟩ := hd
  have h₀ : 0 ≤ k := by
    by_contra! h
    have hh := mul_le_mul_of_nonneg_left (show k ≤ -1 by omega) hq.le
    nlinarith
  have h₁ : k ≤ 1 := by
    by_contra! h
    have hh := mul_le_mul_of_nonneg_left (show 2 ≤ k by omega) hq.le
    nlinarith
  interval_cases k <;> simp_all

/-- It suffices to screen signed-zero pieces of a decomposition in the local regime. -/
theorem local_atom_iff {n q : ℕ} {v : Counts n} (hq : q ∣ n) (hqpos : 0 < q)
    (hv : v ≠ 0) (hzero : n ∣ weight v) (ht : signedTotal q v = q)
    (hb : negativeMass q v < q) :
    IsAtom v ↔ ∀ w : Counts n, w ≤ v → w ≠ 0 → n ∣ weight w → signedTotal q w ≠ 0 := by
  constructor
  · intro ha w hw hn hd hs
    have he := ha.2.2 w hw hn hd
    subst w
    omega
  · intro localTest
    refine ⟨hv, hzero, ?_⟩
    intro w hw hw0 hwdiv
    let t : Counts n := fun i => v i - w i
    have he : w+t=v := by
      funext i
      exact Nat.add_sub_of_le (hw i)
    have ht_le : t ≤ v := fun i => Nat.sub_le _ _
    have hwt : weight w + weight t = weight v := (weight_add w t).symm.trans (congrArg weight he)
    have htdiv : n ∣ weight t := by
      have h : n ∣ weight w + weight t := hwt.symm ▸ hzero
      exact (Nat.dvd_add_iff_right hwdiv).mpr h
    have hst : signedTotal q w + signedTotal q t = q := by rw [← signed_add, he, ht]
    obtain hwz | htz := split_multiple (by exact_mod_cast hqpos) hst
      (by linarith [negMass_bound (q := q) hw])
      (by linarith [negMass_bound (q := q) ht_le]) (dvd_signed hq hwdiv)
    · exact False.elim (localTest w hw hw0 hwdiv hwz)
    · by_cases hz : t = 0
      · simpa [hz] using he
      · exact False.elim (localTest t ht_le hz htdiv htz)

noncomputable def localAt (n q b : ℕ) : ℕ :=
  Nat.card {v : {v : Counts n // IsAtom v} //
    signedTotal q v.val = q ∧ negativeMass q v.val = b}

noncomputable def localCount (g b q : ℕ) : ℕ := localAt (g*q) q b

end A002956
