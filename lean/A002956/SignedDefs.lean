import A002956.PowerMain
import A002956.Diagonal

namespace A002956.Power
noncomputable section

def signedFactor (g : ℕ) := factor g * Leading.amplitude g

/-- The first omitted difference, plus the omitted Watson coefficient
when the elementary formula is used and the row is already present. -/
def signedTerm (b : Bool) (g j : ℕ) :=
  signedFactor g * ((Deep.coeff g j:ℝ) * (Elementary.c * g / 2)^j +
    if b = true ∧ 0 < j then (Deep.coeff g 0:ℝ) * Watson.coefficient g j / Elementary.c^j else 0)

def signedCoeff (b : Bool) (K g : ℕ) :=
  if (K+2-g)%2=0 then signedTerm b g ((K+2-g)/2) else 0

def signedProfile (b : Bool) (K n : ℕ) :=
  ∑ g ∈ Finset.Icc 1 (K+2), signedCoeff b K g * w g n

def signedApprox (b : Bool) (K : ℕ) :=
  if b then Diagonal.elementary K else Diagonal.partition K

end
end A002956.Power
