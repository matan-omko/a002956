import BesselGamma

/-! # Taylor coefficients for the positive-part power -/
open Real Finset
noncomputable section
namespace A002956.PositiveStencil

def falling (p : ℝ) (k : ℕ) := ∏ i ∈ range k, ((i:ℝ)-p)

def binCoeff (p : ℝ) (k : ℕ) := falling p k / (k.factorial:ℝ)

end A002956.PositiveStencil
