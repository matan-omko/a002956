import Mathlib.Data.Real.Basic
import Mathlib.Data.Nat.Factorization.Induction
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Algebra.Ring.Periodic

/-! # Multiplicative divisor dictionaries
A prime-power row sees the two thresholds at exponents e and e+1.
No relation among amplitudes at different exponents is assumed. -/

namespace Minimax

/-- Real divisor rows. At a prime power the three values are zero,
a positive peak and a strictly smaller positive tail. -/
structure Dictionary where
  w : ℕ → ℕ → ℝ
  one (n : ℕ) : w 1 n = 1
  zero {g n : ℕ} (h : ¬g ∣ n) : w g n = 0
  mul {g h : ℕ} (hg : 0 < g) (hh : 0 < h) (hc : g.Coprime h) (n : ℕ) :
    w (g*h) n = w g n * w h n
  diag {g : ℕ} (hg : 0 < g) : 0 < w g g
  peak {p e n : ℕ} (hp : p.Prime) (he : 0 < e) (ha : p^e ∣ n) (hb : ¬ p^(e+1) ∣ n) :
    w (p^e) n = w (p^e) (p^e)
  tail {p e n : ℕ} (hp : p.Prime) (he : 0 < e) (hb : p^(e+1) ∣ n) :
    w (p^e) n = w (p^e) 0
  bounds {p e : ℕ} (hp : p.Prime) (he : 0 < e) :
    0 < w (p^e) 0 ∧ w (p^e) 0 < w (p^e) (p^e)

/-- A prime-power row is observed directly or sandwiched by two adjacent rows. -/
def Seen (S : Set ℕ) (p e : ℕ) : Prop :=
  p^e ∈ S ∨ (1 < e ∧ p^(e-1) ∈ S ∧ p^(e+1) ∈ S)

/-- The gaps in the observed prime-power chains. -/
def Missing (S : Set ℕ) : Set ℕ :=
  {m | ∃ p e : ℕ, p.Prime ∧ 0 < e ∧ m = p^e ∧ ¬Seen S p e}

namespace Dictionary
variable (D : Dictionary)

theorem ne_zero_iff_dvd {g : ℕ} (hg : 0 < g) (n : ℕ) : D.w g n ≠ 0 ↔ g ∣ n := by
  induction g using Nat.recOnPosPrimePosCoprime with
  | h0 => omega
  | h1 => simp [D.one]
  | hp p e hp he =>
    refine ⟨fun h => by_contra (fun hd => h (D.zero hd)), fun h => ?_⟩
    by_cases h' : p^(e+1) ∣ n
    · rw [D.tail hp he h']
      exact (D.bounds hp he).1.ne'
    rw [D.peak hp he h h']
    exact (D.diag hg).ne'
  | h a b ha hb hc ih jh =>
    have h₁ : 0 < a := by omega
    have h₂ : 0 < b := by omega
    rw [D.mul h₁ h₂ hc, mul_ne_zero_iff, ih h₁, jh h₂]
    exact ⟨fun h => hc.mul_dvd_of_dvd_of_dvd h.1 h.2,
      fun h => ⟨dvd_of_mul_right_dvd h, dvd_of_mul_left_dvd h⟩⟩

theorem stable {a b n : ℕ} (ha : 0 < a) (hb : a.Coprime b) :
    D.w a (b*n) = D.w a n := by
  induction a using Nat.recOnPosPrimePosCoprime with
  | h0 => omega
  | h1 => simp [D.one]
  | hp p e hp he =>
    have hc : p.Coprime b := Nat.Coprime.of_dvd_left (dvd_pow_self _ he.ne') hb
    by_cases h : p^e ∣ n
    · by_cases h' : p^(e+1) ∣ n
      · rw [D.tail hp he (dvd_mul_of_dvd_right h' b), D.tail hp he h']
      · have h'' : ¬p^(e+1) ∣ b*n := fun hd => h' ((hc.pow_left _).dvd_of_dvd_mul_left hd)
        rw [D.peak hp he (dvd_mul_of_dvd_right h b) h'', D.peak hp he h h']
    · rw [D.zero (show ¬p^e ∣ b*n from fun hd => h (hb.dvd_of_dvd_mul_left hd)), D.zero h]
  | h x y hx hy hxy ih jh =>
    have h₁ : 0 < x := by omega
    have h₂ : 0 < y := by omega
    rw [D.mul h₁ h₂ hxy, D.mul h₁ h₂ hxy,
      ih h₁ (Nat.Coprime.of_dvd_left (dvd_mul_right x y) hb),
      jh h₂ (Nat.Coprime.of_dvd_left (dvd_mul_left y x) hb)]

theorem diag_mul {g h : ℕ} (hg : 0 < g) (hh : 0 < h) (hc : g.Coprime h) :
    D.w (g*h) (g*h) = D.w g g * D.w h h := by
  rw [D.mul hg hh hc, D.stable hh hc.symm, mul_comm g h, D.stable hg hc]

end Dictionary
end Minimax
