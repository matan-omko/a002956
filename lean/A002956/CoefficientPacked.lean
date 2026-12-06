import A002956.CoefficientBits
import A002956.LargePairLedgerBits

namespace A002956.Transfer
open ProfileRow

/-- Correctness of the packed-integer implementation for all color counts and defects. -/
theorem fast_correct (g b : ℕ) [NeZero g] :
    rowPoly g b = packedPoly g b (ledgerBits g b) :=
  packedPoly_correct (ledgerBits g b) (ledgerBits_conditional pushBits_correct)
    (stepBits_correct b) (initialBits_correct g)

end A002956.Transfer
