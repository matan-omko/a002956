import A002956.CircleArc
import Mathlib.Algebra.Polynomial.Div

namespace A002956.Watson
open Polynomial Finset CircleArc
noncomputable section

/-- Chebyshev polynomial in the variable u = √(1-z). -/
def T : ℕ → Polynomial ℝ
  | 0 => 1
  | 1 => Polynomial.X
  | n+2 => 2*Polynomial.X*T (n+1) - T n

/-- Synthetic division at u=1 successively extracts the coefficients of
T_{g+2}(u)/u in powers of z=1-u². -/
def Q (g : ℕ) : ℕ → Polynomial ℝ
  | 0 => T (g+2)
  | h+1 =>
    (C ((Q g h).eval 1 / 2^h) * Polynomial.X * (1+Polynomial.X)^h - Q g h)
      /ₘ (Polynomial.X - C 1)

def localCoeff (g h : ℕ) : ℝ := (Q g h).eval 1 / 2^h

def poly (g k : ℕ) (z : ℝ) := ∑ h ∈ range k, localCoeff g h * z^h

def coefficient (g h : ℕ) : ℝ := localCoeff g h * mom h / 2^h

def series (g d : ℕ) (x : ℝ) := ∑ h ∈ range (d+1), coefficient g h / x^h

theorem T_eval (n : ℕ) (u : ℝ) : (T n).eval u = ch n u := by
  induction n using Nat.twoStepInduction with
  | zero => simp [T,ch]
  | one => simp [T,ch]
  | more n h h' => simp [T,ch,h,h']

theorem localCoeff_zero (g : ℕ) : localCoeff g 0 = 1 := by
  have he := ch_cos (g+2) 0
  simpa [localCoeff,Q,T_eval] using he

theorem coefficient_zero (g : ℕ) : coefficient g 0 = 1 := by
  simp [coefficient,localCoeff_zero,mom_zero]

end
end A002956.Watson
