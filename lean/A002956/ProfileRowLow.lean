import A002956.ProfileRowFull
import A002956.CoefficientReach

namespace A002956.ProfileRow
open Balance LiftedParts Finset
noncomputable section
variable {n g b q : ℕ}

def tint (g q : ℕ) (v : Counts n) : ZMod g :=
  ∑ i, (v i:ZMod g)*(turns q i.val:ZMod g)

def Low (q : ℕ) (v : Counts n) : Prop :=
  ∀ i, 0<rep q i.val → v i=0

def Pass (g q : ℕ) (l : Counts n) (X : ℕ → ZMod g → Prop) : Prop :=
  ∀ w : Counts n, w ≤ l → w ≠ 0 → ¬ X (negativeMass q w).toNat (-(tint g q w))

structure ValidLow (g b q : ℕ) (X : ℕ → ZMod g → Prop) (l : Counts (g*q)) : Prop where
  low : Low q l
  neg : negativeMass q l=b
  bounded : ∀ hq : 0<q, ∃ tag : Ledger g b, Reads hq tag l
  pass : Pass g q l X

def score (g b q : ℕ) (X : ℕ → ZMod g → Prop) : ℝ :=
  Nat.card {l : Counts (g*q) // ValidLow g b q X l}

end
end A002956.ProfileRow
