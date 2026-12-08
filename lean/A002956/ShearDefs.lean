import A002956.NewtonSignWeight

namespace A002956.Shear
noncomputable section

abbrev Idx (g b : ℕ) := Fin b × Fin g
abbrev Pos (g b : ℕ) := (i : Idx g b) → Fin (b/(i.1.val+1)+1)

def wt {R : Type*} [CommRing R] (z : R) {g b : ℕ} (i : Idx g b) (k : ℕ) := Cubic.wt z i.1 k
def weight {R : Type*} [CommRing R] (z : R) {g b : ℕ} (x : Pos g b) := ∏ i, wt z i (x i).val

def reach {g b : ℕ} (x : Pos g b) (m : ℕ) (r : ZMod g) : Prop :=
  m≤b ∧ ∃ a : Idx g b → ℕ, (∀ i, a i ≤ (x i).val) ∧ (∑ i, (i.1.val+1)*a i)=m ∧
    ∑ i, (a i : ZMod g)*i.2.val=r

abbrev Ticket (g b : ℕ) := (x : Pos g b) × {v : Balance.Ledger g b // ProfileRow.Admissible (reach x) v}

end
end A002956.Shear
