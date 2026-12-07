import A002956.SignAsymptotic
import A002956.SignSeparation
import A002956.SignCounting

/-!
# The eventual sign in Pommerening's first question

This part of the classification, including the exact counting formula up to
an additive constant, is independent of the prime number theorem.
-/

namespace A002956.Sign
open Filter Topology Pommerening

/-- The count with the singleton zero removed, compared to the proposed bound. -/
def above (n : ℕ) : Prop := n * partitions 1 n < ell n

noncomputable def B := countUpTo above

private theorem denom_pos : ∀ᶠ n : ℕ in atTop, 0 < (n : ℝ) * partitions 1 n := by
  filter_upwards [leading_equivalents.2.1.eventually_const_lt zero_lt_one,
    eventually_gt_atTop (0 : ℕ)] with n h hn
  have hpart : 0 < partitions 1 n := by
    by_contra! he
    simp [scale, Nat.eq_zero_of_le_zero he] at h
  positivity

/-- The actual sign dichotomy in the original integer variables, including
the absence of ties for every sufficiently large modulus. -/
theorem classification :
    ∀ᶠ n : ℕ in atTop,
      (n * partitions 1 n < ell n ↔ n.Prime ∨ primeSquare n) ∧
      (ell n < n * partitions 1 n ↔ ¬ n.Prime ∧ ¬ primeSquare n) := by
  filter_upwards [separate (D := D) (c := lam) D_asymptotic D_bad lam_bounds,
    denom_pos, eventually_gt_atTop (0 : ℕ)] with n h hd hn
  have hq : 0 < Real.sqrt n := by positivity
  have hp : (0 < D n) ↔ n * partitions 1 n < ell n := by
    rw [D, mul_pos_iff_of_pos_left hq, sub_pos, lt_div_iff₀ hd, one_mul]
    exact_mod_cast Iff.rfl
  have hm : (D n < 0) ↔ ell n < n * partitions 1 n := by
    rw [D, ← mul_zero (Real.sqrt n), mul_lt_mul_left hq, sub_neg, div_lt_iff₀ hd, one_mul]
    exact_mod_cast Iff.rfl
  exact ⟨hp.symm.trans h.1, hm.symm.trans h.2⟩

theorem above_iff : ∀ᶠ n : ℕ in atTop, above n ↔ n.Prime ∨ primeSquare n :=
  classification.mono fun _ h => h.1

/-- The constant records the finite signed discrepancy at small moduli. -/
theorem eventual_count :
    ∃ C : ℤ, ∀ᶠ n : ℕ in atTop,
      (B n : ℤ) = (Nat.primeCounting n : ℤ) + Nat.primeCounting (Nat.sqrt n) + C :=
  count_eventually above_iff

theorem D_primes : Tendsto D (atTop ⊓ 𝓟 {n : ℕ | n.Prime}) (𝓝 lam) :=
  prime_limit (D := D) (c := lam) D_asymptotic

theorem D_squares : Tendsto D (atTop ⊓ 𝓟 {n : ℕ | primeSquare n}) (𝓝 (lam-1)) :=
  primeSquare_limit (D := D) (c := lam) D_asymptotic

theorem D_others (ε : ℝ) (hε : 0 < ε) : ∀ᶠ n : ℕ in atTop,
    ¬ n.Prime → ¬ primeSquare n → D n ≤ lam - 2 + ε :=
  other_bound (D := D) (c := lam) D_asymptotic D_bad
    (zero_le_one.trans lam_bounds.1.le) ε hε

end A002956.Sign
