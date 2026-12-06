import A002956.ProfileRowBranch
import A002956.CoefficientBits
import A002956.LargePairLedgerBits

namespace A002956.ProfileRow
open Transfer
variable {g b : ℕ}

/-- An independent finite certificate for a subtree rooted at a packed state. -/
theorem certify_packed (i : Fin b × Fin g) (L : List (Fin b × Fin g))
    (X : ℕ) (cap : ℕ) (ps : List (List ℤ)) (dst : List ℤ)
    (hw : b/(i.1.val+1)=cap)
    (hn : ¬(0<b ∧ fullBool g b (readBits g X) = true))
    (hd : combine (i.1.val+1) (fun k => ps[k]?.getD []) cap = dst)
    (ha : ∀ k ≤ cap, runBits g b (ledgerBits g b) L ((stepBits g b (i.1.val+1) i.2.val)^[k] X) =
      ps[k]?.getD []) : runBits g b (ledgerBits g b) (i::L) X = dst := by
  rw [runBits,if_neg hn,hw,chain_spec]
  simp only [force_eq]
  exact (combine_congr _ _ ha).trans hd

end A002956.ProfileRow
