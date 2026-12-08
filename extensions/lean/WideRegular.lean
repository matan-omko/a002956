import A002956.CoreTypes
import A002956.DeepCount

/-! Regularity at a fixed fraction of the square root. -/
namespace A002956.Wide
structure Regular {n : ℕ} (g q h C : ℕ) (m : Counts n) : Prop where
  height : 1 ≤ h
  range : 12*h < q
  cap_range : 8*C < q
  cap : ∀ i, m i ≠ 0 → |rep q i.val| ≤ (C:ℤ)
  dense : (CoreTypes.gaps q h m).card < h*g
  budget : 2*negativeMass q m ≤ (q:ℤ)
  product : ∃ R : ℕ, 6*R < q ∧ 2*q ≤ h*g*R ∧ 4*R*C < h*q

def good {n : ℕ} {K : ℕ → ℕ} (h C : ℕ → ℕ) (r : Deep.Omitted 0 K n) :=
  Regular r.1.val (n/r.1.val) (h r.1.val) (C r.1.val) r.2.2.2.val.val

end A002956.Wide
