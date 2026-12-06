import A002956.QuantRowsSum
import A002956.QuantRowsProfile

namespace A002956.Explicit
open Finset Real
noncomputable section

theorem quant_rows {n : ℕ} (h : Range n) (lo : Lower n)
    (henv : ∀ g q : ℕ, n=g*q → 0<g → g≤9 → Envelope n g q) :
    |Deep.localSum 9 n - E n| ≤ exp (10^28) * remainderScale n := by
  let B := exp (10^28) * remainderScale n
  have hb : 0 ≤ B := by unfold B remainderScale scale rate; positivity
  refine (sum_profiles (n:=n) (B:=3*(B/1000)) (by positivity) ?_).trans ?_
  · intro g q b eq hg hi hdef
    exact profile_bound h lo eq hg hi hdef (henv g q eq hg hi)
  · change 81 * (3 * (B / 1000)) ≤ B
    linarith

end
end A002956.Explicit
