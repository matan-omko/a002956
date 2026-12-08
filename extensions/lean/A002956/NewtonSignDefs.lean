import A002956.ProfileRowCheck

namespace A002956.Cubic
noncomputable section

abbrev Pos (b : ℕ) := (i : Fin b) → Fin (b/(i.val+1)+1)

def wt {R : Type*} [CommRing R] (z : R) {b : ℕ} (i : Fin b) (k : ℕ) : R :=
  z^((i.val+1)*k) * (if k < b/(i.val+1) then 1-z^(i.val+1) else 1)

def reach {b : ℕ} (x : Pos b) (m : ℕ) (_ : ZMod 1) : Prop :=
  m≤b ∧ ∃ a : Fin b → ℕ, (∀ i, a i ≤ (x i).val) ∧ ∑ i, (i.val+1)*a i=m

end
end A002956.Cubic
