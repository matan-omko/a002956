import A002956.DefectSeries

/-! Specializing the defect expansion at a nilpotent difference. -/
namespace A002956.Cubic
open Finset Deep DeepProfile Transfer
noncomputable section

variable {R : Type*} [CommRing R]

def horner (z : R) : List ℤ → R
  | [] => 0
  | a::p => (a:R) + z*horner z p

def slice (z : R) (m r : ℕ) :=
  (1-z^r)^(m+3-r) * ((1-z^(3-r))^(m/2+1) + (1+z^(3-r)) *
    ∑ i ∈ range (m/2+1), (1-z^(3-r))^(m+1-i))

end
end A002956.Cubic
