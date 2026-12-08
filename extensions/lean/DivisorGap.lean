import Mathlib

/-! Arithmetic criteria for the absence of intermediate divisors. -/
namespace A002956.ArithmeticLaw

/-- Below the square root, divisors are either bounded or within
a bounded factor of the square root. -/
def Gap (B n : ℕ) : Prop :=
  ∀ d : ℕ, d ∣ n → d ≤ B ∨ n ≤ B^2 * d^2

/-- Apart from bounded inputs, a bounded cofactor times one prime
or two comparable primes, allowing a repeated prime. -/
def Shape (K n : ℕ) : Prop :=
  n ≤ K ∨
  (∃ b p : ℕ, b ≤ K ∧ p.Prime ∧ n = b*p) ∨
  (∃ b p q : ℕ, b ≤ K ∧ p.Prime ∧ q.Prime ∧ p ≤ q ∧ q ≤ K*p ∧ n = b*p*q)

end A002956.ArithmeticLaw
