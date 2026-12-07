import Mathlib.Data.Nat.Totient
import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The totient deficit at scale √n separates primes, prime squares and other moduli. -/

namespace A002956.Sign

noncomputable def gap (n : ℕ) : ℝ := ((n : ℝ) - (n.totient : ℝ)) / Real.sqrt n

def primeSquare (n : ℕ) : Prop := ∃ p : ℕ, p.Prime ∧ n = p ^ 2

theorem prime_coprime_six {p : ℕ} (hp : p.Prime) (h : 6 < p) : Nat.Coprime p 6 :=
  hp.coprime_iff_not_dvd.mpr (fun hd => not_le_of_gt h (Nat.le_of_dvd (by decide) hd))

/-- The multiples of p alone account for q nonunits modulo pq. -/
theorem totient_mul_bound {p : ℕ} (hp : p.Prime) (q : ℕ) :
    (p * q).totient + q ≤ p * q := by
  induction q using Nat.strong_induction_on with
  | h q ih =>
    by_cases hq : q = 0
    · simp [hq]
    by_cases hd : p ∣ q
    · obtain ⟨r, rfl⟩ := hd
      have hr : 0 < r := Nat.pos_of_ne_zero (fun h => hq (by simp [h]))
      have hlt : r < p * r := by simpa using Nat.mul_lt_mul_of_pos_right hp.one_lt hr
      rw [Nat.totient_mul_of_prime_of_dvd hp (dvd_mul_right p r), ← Nat.mul_add]
      exact Nat.mul_le_mul_left p (ih r hlt)
    · rw [Nat.totient_mul_of_prime_of_not_dvd hp hd]
      have h := Nat.mul_le_mul_left (p - 1) (Nat.totient_le q)
      calc
        _ ≤ (p - 1) * q + q := Nat.add_le_add_right h q
        _ = p * q := by rw [← Nat.succ_mul, Nat.sub_one, Nat.succ_pred_eq_of_pos hp.pos]

theorem bad_totient {n : ℕ} (h : ¬ Nat.Coprime n 6) : 3 * n.totient ≤ 2 * n := by
  by_cases h₂ : 2 ∣ n
  · obtain ⟨q, rfl⟩ := h₂
    have := totient_mul_bound Nat.prime_two q
    omega
  by_cases h₃ : 3 ∣ n
  · obtain ⟨q, rfl⟩ := h₃
    have := totient_mul_bound Nat.prime_three q
    omega
  exact (h ((Nat.prime_two.coprime_iff_not_dvd.mpr h₂).symm.mul_right
    (Nat.prime_three.coprime_iff_not_dvd.mpr h₃).symm)).elim

theorem gap_prime {p : ℕ} (hp : p.Prime) : gap p = 1 / Real.sqrt p := by
  rw [gap, Nat.totient_prime hp, Nat.cast_sub hp.one_lt.le, Nat.cast_one]
  ring

theorem gap_primeSquare {n : ℕ} (hn : primeSquare n) : gap n = 1 := by
  obtain ⟨p, hp, rfl⟩ := hn
  have hp' : 0 < (p : ℝ) := by exact_mod_cast hp.pos
  rw [gap, Nat.totient_prime_pow_succ hp 1, pow_one, Nat.cast_pow, Nat.cast_mul,
    Nat.cast_sub hp.one_lt.le, Nat.cast_one, Real.sqrt_sq hp'.le, div_eq_iff hp'.ne']
  ring

theorem gap_mul {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q) :
    gap (p * q) = ((p : ℝ) + (q : ℝ) - 1) / Real.sqrt ((p : ℝ) * q) := by
  rw [gap, Nat.totient_mul ((Nat.coprime_primes hp hq).mpr hne),
    Nat.totient_prime hp, Nat.totient_prime hq, Nat.cast_mul, Nat.cast_mul,
    Nat.cast_sub hp.one_lt.le, Nat.cast_sub hq.one_lt.le, Nat.cast_one]
  ring

/-- For n = pq with p its least prime factor and q composite, q ≥ p².
Once n ≥ 64 this implies q ≥ 4p, hence q ≥ 2√n. -/
private theorem large_cofactor {n p q : ℕ} (hn : 64 ≤ n) (he : n = p * q)
    (hp : p = n.minFac) (hq : 1 < q) (hc : ¬ q.Prime) : 4 * p ≤ q := by
  have hdiv : q ∣ n := ⟨p, he.trans (Nat.mul_comm p q)⟩
  have hmin : p ≤ q.minFac := by
    rw [hp]
    exact Nat.minFac_le_of_dvd (Nat.minFac_prime hq.ne').two_le
      ((Nat.minFac_dvd q).trans hdiv)
  have hsq : p ^ 2 ≤ q :=
    (Nat.pow_le_pow_left hmin 2).trans (Nat.minFac_sq_le_self (by omega) hc)
  by_cases h : 4 ≤ p
  · simpa [sq] using (Nat.mul_le_mul_right p h).trans (by simpa [sq] using hsq : p * p ≤ q)
  · have h' : p * q ≤ 4 * q := Nat.mul_le_mul_right q (by omega)
    omega

/-- The bound is asymptotically attained on products of two close distinct primes. -/
theorem gap_lower {n : ℕ} (hn : 64 ≤ n) (hp : ¬ n.Prime) (hs : ¬ primeSquare n) :
    2 - 1 / Real.sqrt n ≤ gap n := by
  let p := n.minFac
  have hprime : p.Prime := Nat.minFac_prime (by omega)
  obtain ⟨q, he⟩ : p ∣ n := Nat.minFac_dvd n
  have hq : 1 < q := by
    have hlt : p < n := (Nat.not_prime_iff_minFac_lt (by omega)).mp hp
    by_contra h
    have hle := Nat.mul_le_mul_left p (show q ≤ 1 by omega)
    omega
  have hn' : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hr := Real.sqrt_pos.mpr hn'
  by_cases hc : q.Prime
  · have hne : p ≠ q := by
      intro h
      exact hs ⟨p, hprime, by simpa [sq, ← h] using he⟩
    have he' : (n : ℝ) = (p : ℝ) * q := by exact_mod_cast he
    have ham : Real.sqrt n ≤ ((p : ℝ) + q) / 2 := by
      rw [Real.sqrt_le_left (by positivity), he']
      nlinarith [sq_nonneg ((p : ℝ) - q)]
    have hg := gap_mul hprime hc hne
    rw [← he, ← he'] at hg
    rw [hg, le_div_iff₀ hr, sub_mul, div_mul_cancel₀ _ hr.ne']
    linarith
  · have hbig : 4 * (p : ℝ) ≤ q := by
      exact_mod_cast large_cofactor hn he rfl hq hc
    have hsqrt : Real.sqrt n ≤ (q : ℝ) / 2 := by
      rw [Real.sqrt_le_left (by positivity), he, Nat.cast_mul]
      nlinarith [mul_le_mul_of_nonneg_right hbig (Nat.cast_nonneg (α := ℝ) q)]
    have htot : (n.totient : ℝ) + q ≤ (n : ℝ) := by
      rw [he]
      exact_mod_cast totient_mul_bound hprime q
    rw [gap, le_div_iff₀ hr, sub_mul, div_mul_cancel₀ _ hr.ne']
    linarith

end A002956.Sign
