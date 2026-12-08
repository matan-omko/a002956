import A002956.NewtonSignDefs

namespace A002956.Cubic

/-- Forbid the full opposite residue class and the first t+1 parts of
residue s. If d is positive, allow exactly one copy of that part. -/
def band {b : ℕ} (s t d : ℕ) (x : Pos b) : Prop :=
  ∀ i : Fin b, ((i.val+1)%3=3-s ∨ ((i.val+1)%3=s ∧ i.val+1≤3*t+s)) →
    (x i).val = if i.val+1=d then 1 else 0

end A002956.Cubic
