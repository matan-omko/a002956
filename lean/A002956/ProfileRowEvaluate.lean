import A002956.ProfileRowSplit
import A002956.CoefficientLedger
import A002956.ShapeTransport

namespace A002956.ProfileRow
open Balance LiftedParts Finset Transfer
noncomputable section
variable {g b q : ℕ}

/-- For every defect, the full local count is a finite transfer applied to
the unrestricted partition sequence. The alphabet and the scores are
independent of the ambient order. -/
theorem count_eval (room : 2*b<q) (g : ℕ) :
    (count g b q : ℝ) =
      evaluate (fun i : Fin b × Fin g => i.1.val+1) (fun i => b/(i.1.val+1))
        (fun i => addPair b (i.1.val+1) (i.2.val : ZMod g))
        (ledgerScore g b) (partitionPart g)
        ((List.finRange b).product (List.finRange g)) (fun m r => m=0 ∧ r=0) (q+b) := by
  rw [split_count room]
  simp_rw [score_eq_ledger room]
  exact transport g (q+b) b (by omega) (ledgerScore g b)

end
end A002956.ProfileRow
