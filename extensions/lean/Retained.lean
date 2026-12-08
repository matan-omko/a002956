import GeometricWindow
import CorrectionDefs
namespace A002956.GeometricSieve
noncomputable section
open Finset Correction

def retained (m n : ℕ) : ℕ :=
  ∑ g ∈ Correction.rows m n, (n/g).totient * ∑ b ∈ insert 0 (defects m g), localCount g b (n/g)
end
end A002956.GeometricSieve
