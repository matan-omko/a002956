import A002956.ProfileRowTable
import A002956.ProfileRowEvaluate
import A002956.LargePairLedger
import A002956.CoefficientOne

namespace A002956.Transfer
open ProfileRow

theorem rowPoly_correct (g b m : ℕ) [NeZero g] (f : ℕ → ℝ) :
    evaluate (fun i : Fin b × Fin g => i.1.val+1) (fun i => b/(i.1.val+1))
      (fun i => addPair b (i.1.val+1) (i.2.val : ZMod g)) (ledgerScore g b) f
      ((List.finRange b).product (List.finRange g)) (fun n r => n=0 ∧ r=0) m =
    evalPoly f m (rowPoly g b) :=
  rowPoly_conditional g b m f (fun h => ledger_certificate h)

end A002956.Transfer

namespace A002956.ProfileRow
open Transfer Filter
variable {g b q : ℕ}

/-- Uniform exact formula for every individual defect before the large-part cutoff. -/
theorem defect_count (hg : 1 ≤ g) (room : 2*b < q) :
    (count g b q : ℝ) = evalPoly (partitionPart g) (q+b) (rowPoly g b) := by
  letI : NeZero g := ⟨by omega⟩
  exact (count_eval room g).trans (rowPoly_correct g b (q+b) _)

/-- The test for a row is one closed Boolean computation. -/
theorem checked (hg : 1 ≤ g) (hG : g ≤ 9)
    (cert : rowCheck g (rowPoly g) = true) : Identity g := by
  apply assemble_identity hg hG (rowPoly g) _ cert
  intro b _
  filter_upwards [eventually_gt_atTop (2*b)] with q hq
  exact defect_count hg hq

/-- It is equally possible to check the defect polynomials separately. -/
theorem of_entries (hg : 1 ≤ g) (hG : g ≤ 5)
    (cert : ∀ b ≤ maxDefect g, Entry g b) : Identity g := by
  apply assemble_identity hg (by omega) (defectTable g) _ (table_check hg hG)
  intro b hb
  filter_upwards [eventually_gt_atTop (2*b)] with q hq
  rw [defect_count hg hq,show rowPoly g b = defectTable g b from cert b hb]

theorem one : Identity 1 := checked (by decide) (by decide) cert_one

end A002956.ProfileRow
