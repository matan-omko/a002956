import A002956.TransferBits

namespace A002956.Transfer
open ProfileRow

variable {g b : ℕ}

theorem force_eq {α : Type} (f : ℕ → α) (k : ℕ) : forceNat f k = f k := by
  cases k <;> rfl

theorem runBits_correct (score : ℕ → ℕ)
    (hs : ∀ X : ℕ, score X = ledgerCompute g b (readBits g X))
    (step : ∀ j c X : ℕ, readBits g (stepBits g b j c X) = stepBool g b j c (readBits g X))
    (L : List (Fin b × Fin g)) (X : ℕ) :
    runBits g b score L X = rowRun g b L (readBits g X) := by
  have compat (k j c X : ℕ) :
      readBits g ((stepBits g b j c)^[k] X) = (stepBool g b j c)^[k] (readBits g X) := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply',Function.iterate_succ_apply',step,ih]
  induction L generalizing X with
  | nil => simp only [runBits,rowRun,hs]
  | cons i L ih =>
    rw [runBits,rowRun]
    simp only [force_eq,ih,compat]

def packedPoly (g b : ℕ) (score : ℕ → ℕ) :=
  runBits g b score ((List.finRange b).product (List.finRange g)) 1

theorem packedPoly_correct (score : ℕ → ℕ)
    (hs : ∀ X : ℕ, score X = ledgerCompute g b (readBits g X))
    (step : ∀ j c X : ℕ, readBits g (stepBits g b j c X) = stepBool g b j c (readBits g X))
    (init : readBits g 1 = initialBool g) :
    rowPoly g b = packedPoly g b score := by
  rw [packedPoly,runBits_correct score hs step,init,rowPoly]

end A002956.Transfer
