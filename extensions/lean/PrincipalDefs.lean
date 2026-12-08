import WindowDefs
import A002956.PowerPolynomial

namespace A002956.Correction
noncomputable section
open Finset
open scoped Classical

def mainTerm (g k : ℕ) := PositiveStencil.bessel g 0 1 ((k:ℝ)-g/24)

def frozenRow (P : ℕ → ℕ → ℝ) (m g q : ℕ) :=
  Power.prefactor g q * ((Nat.card {v : Counts g // ZeroFree v}:ℝ)* P g q +
    ∑ b ∈ defects m g, signedDefect P (g*q) g b) / g

end
end A002956.Correction
