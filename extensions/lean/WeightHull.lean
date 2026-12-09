import Hull
import ArithmeticWeight
import Mathlib.Algebra.BigOperators.Associated
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

/-!
# The complete information in an arbitrary sample of totient weights

A prime product with factors a(p)/p, 0 < a(p) < p, remembers its entire
support. Thus the weight of row d reveals divisibility by d and by every
d*p with p prime dividing d. Taking the LCM hull characterizes every
recoverable row, including composite rows far beyond a sample.
-/

namespace Minimax.Hull
open Finset Arithmetic

section PrimeProducts

variable {a : ℕ → ℕ} {s t : Finset ℕ}

private theorem support_subset (ha : ∀ p : ℕ, p.Prime → 0 < a p ∧ a p < p)
    (hs : ∀ p ∈ s, Nat.Prime p) (ht : ∀ p ∈ t, Nat.Prime p)
    (he : (∏ p ∈ s, (a p : ℝ) / p) = ∏ p ∈ t, (a p : ℝ) / p) : s ⊆ t := by
  let F := fun p : ℕ => (a p : ℝ) / p
  have hc : 0 < ∏ p ∈ s ∩ t, F p := by
    apply prod_pos
    intro p h
    have hp := hs p (mem_inter.mp h).1
    exact div_pos (by exact_mod_cast (ha p hp).1) (by exact_mod_cast hp.pos)
  have h : (∏ p ∈ s \ t, (a p : ℝ) / p) = ∏ p ∈ t \ s, (a p : ℝ) / p := by
    apply mul_left_cancel₀ hc.ne'
    change (∏ p ∈ s ∩ t, F p) * (∏ p ∈ s \ t, F p) =
      (∏ p ∈ s ∩ t, F p) * (∏ p ∈ t \ s, F p)
    rw [prod_inter_mul_prod_diff, inter_comm, prod_inter_mul_prod_diff]
    exact he
  have hs' : 0 < ∏ p ∈ s \ t, (p : ℝ) :=
    prod_pos fun p hp => by exact_mod_cast (hs p (mem_sdiff.mp hp).1).pos
  have ht' : 0 < ∏ p ∈ t \ s, (p : ℝ) :=
    prod_pos fun p hp => by exact_mod_cast (ht p (mem_sdiff.mp hp).1).pos
  rw [prod_div_distrib, prod_div_distrib, div_eq_div_iff hs'.ne' ht'.ne'] at h
  have hx : (∏ p ∈ s \ t, a p) * (∏ p ∈ t \ s, p) =
      (∏ p ∈ t \ s, a p) * (∏ p ∈ s \ t, p) := by
    apply Nat.cast_injective (R := ℝ)
    simp only [Nat.cast_mul, Nat.cast_prod]
    exact h
  apply Classical.byContradiction
  intro hn
  let p := (s \ t).max' (sdiff_nonempty.mpr hn)
  have hp : p ∈ s \ t := max'_mem _ _
  have prime := hs p (mem_sdiff.mp hp).1
  have hd : p ∣ (∏ q ∈ s \ t, a q) * (∏ q ∈ t \ s, q) := by
    rw [hx]
    exact dvd_mul_of_dvd_right (dvd_prod_of_mem (fun q => q) hp) _
  rcases prime.dvd_mul.mp hd with h₁ | h₂
  · obtain ⟨q,hq,hpq⟩ := (prime.prime.dvd_finset_prod_iff a).mp h₁
    obtain ⟨hq₀,hq₁⟩ := ha q (hs q (mem_sdiff.mp hq).1)
    exact (Nat.lt_irrefl p) ((Nat.le_of_dvd hq₀ hpq).trans_lt
      (hq₁.trans_le (le_max' _ _ hq)))
  · obtain ⟨q,hq,hpq⟩ := (prime.prime.dvd_finset_prod_iff (fun q => q)).mp h₂
    have heq := ((Nat.dvd_prime (ht q (mem_sdiff.mp hq).1)).mp hpq).resolve_left prime.ne_one
    exact (mem_sdiff.mp hp).2 (heq.symm ▸ (mem_sdiff.mp hq).1)

/-- A product of arbitrary positive proper fractions with distinct prime
denominators identifies the set of denominators when the numerators are fixed. -/
theorem prime_product_injective (ha : ∀ p : ℕ, p.Prime → 0 < a p ∧ a p < p)
    (hs : ∀ p ∈ s, Nat.Prime p) (ht : ∀ p ∈ t, Nat.Prime p) :
    ((∏ p ∈ s, (a p : ℝ) / p) = ∏ p ∈ t, (a p : ℝ) / p) ↔ s = t :=
  ⟨fun he => Subset.antisymm (support_subset ha hs ht he) (support_subset ha ht hs he.symm),
   fun he => by rw [he]⟩

theorem step_product_injective (hs : ∀ p ∈ s, Nat.Prime p) (ht : ∀ p ∈ t, Nat.Prime p) :
    (∏ p ∈ s, stepFactor p) = ∏ p ∈ t, stepFactor p ↔ s = t := by
  have step : ∀ u : Finset ℕ, (∀ p ∈ u, Nat.Prime p) →
      (∏ p ∈ u, stepFactor p) = ∏ p ∈ u, (↑(p-1 : ℕ) : ℝ) / p := by
    intro u hu
    apply prod_congr rfl
    intro p hp
    have hn := hu p hp
    have h0 : (p : ℝ) ≠ 0 := by exact_mod_cast hn.ne_zero
    rw [stepFactor, Nat.cast_sub hn.one_le, Nat.cast_one, sub_div, div_self h0, one_div]
  rw [step s hs, step t ht]
  exact prime_product_injective (a := fun p => p-1)
    (fun p hp => ⟨Nat.sub_pos_of_lt hp.one_lt, Nat.sub_lt hp.pos Nat.zero_lt_one⟩) hs ht

end PrimeProducts

/-- The tests encoded by one totient row. -/
def marks (d : ℕ) : Set ℕ :=
  {r | r = d ∨ ∃ p ∈ d.primeFactors, r = d*p}

theorem marks_pos {d r : ℕ} (hd : 0 < d) (hr : r ∈ marks d) : 0 < r := by
  rcases hr with rfl | ⟨p,hp,rfl⟩
  · exact hd
  · exact Nat.mul_pos hd (Nat.prime_of_mem_primeFactors hp).pos

private theorem mul_same_iff {d : ℕ} (hd : 0 < d) (x y : ℕ) :
    (d.gcd x).primeFactors = (d.gcd y).primeFactors ↔ Same (marks d) (d*x) (d*y) := by
  have mem : ∀ p z, p ∈ (d.gcd z).primeFactors ↔ p ∈ d.primeFactors ∧ p ∣ z := by
    intro p z
    simp only [Nat.mem_primeFactors, Nat.dvd_gcd_iff,
      (Nat.gcd_pos_of_pos_left z hd).ne', hd.ne', ne_eq, not_false_eq_true, and_true, and_assoc]
  constructor
  · intro h r hr
    rcases hr with rfl | ⟨p,hp,rfl⟩
    · exact iff_of_true (dvd_mul_right _ _) (dvd_mul_right _ _)
    · rw [Nat.mul_dvd_mul_iff_left hd, Nat.mul_dvd_mul_iff_left hd]
      have e := (mem p x).symm.trans ((show p ∈ (d.gcd x).primeFactors ↔
          p ∈ (d.gcd y).primeFactors by rw [h]).trans (mem p y))
      simpa only [hp, true_and] using e
  · intro h
    ext p
    rw [mem, mem]
    exact and_congr_right fun hp => by
      simpa only [Nat.mul_dvd_mul_iff_left hd] using
        h (d*p) (Or.inr ⟨p,hp,rfl⟩)

theorem weight_same_iff {d : ℕ} (hd : 0 < d) (x y : ℕ) :
    w d x = w d y ↔ Same (marks d) x y := by
  have key : d ∈ marks d := Or.inl rfl
  have sep : w d x = w d y → (d ∣ x ↔ d ∣ y) := by
    intro h
    rw [← w_ne_zero_iff_dvd hd, ← w_ne_zero_iff_dvd hd, h]
  by_cases hx : d ∣ x
  · by_cases hy : d ∣ y
    · obtain ⟨u,rfl⟩ := hx
      obtain ⟨v,rfl⟩ := hy
      have ht : (d.totient : ℝ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr hd).ne'
      rw [w_factors hd, w_factors hd, div_left_inj' ht,
        step_product_injective (fun _ h => Nat.prime_of_mem_primeFactors h)
          (fun _ h => Nat.prime_of_mem_primeFactors h), mul_same_iff hd]
    · exact iff_of_false (fun e => hy ((sep e).mp hx)) (fun h => hy ((h d key).mp hx))
  · by_cases hy : d ∣ y
    · exact iff_of_false (fun e => hx ((sep e).mpr hy)) (fun h => hx ((h d key).mpr hy))
    · refine iff_of_true ((w_of_not_dvd hx).trans (w_of_not_dvd hy).symm) ?_
      intro r hr
      have h : d ∣ r := by
        rcases hr with rfl | ⟨p,_,rfl⟩
        · exact dvd_rfl
        · exact dvd_mul_right _ _
      exact iff_of_false (fun e => hx (h.trans e)) (fun e => hy (h.trans e))

theorem weight_encodes : Encodes w marks := by
  intro d x y hx hy
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · have nx : ¬0 ∣ x := by simpa using hx.ne'
    have ny : ¬0 ∣ y := by simpa using hy.ne'
    refine iff_of_true ((w_of_not_dvd nx).trans (w_of_not_dvd ny).symm) ?_
    intro r hr
    have hr₀ : r = 0 := by simpa [marks] using hr
    subst r
    exact iff_of_false nx ny
  · exact weight_same_iff hd x y

/-- The canonical representative of every observation class. -/
theorem weight_projection_iff (S : Set ℕ) {x y : ℕ} (hx : 0 < x) (hy : 0 < y) :
    (∀ d ∈ S, w d x = w d y) ↔
    projection (tests marks S) x = projection (tests marks S) y :=
  (weight_encodes.same_iff S hx hy).trans (same_iff_projection_eq hx hy)

/-- An exact test for recovering any row from any sample, finite or infinite. -/
theorem recover_weight_iff (S : Set ℕ) {g : ℕ} (hg : 0 < g) :
    (∀ x y : ℕ, 0 < x → 0 < y → (∀ d ∈ S, w d x = w d y) → w g x = w g y) ↔
    ∀ r ∈ marks g, projection (tests marks S) r = r :=
  weight_encodes.recover_iff S g (fun _ hr => marks_pos hg hr)

end Minimax.Hull
