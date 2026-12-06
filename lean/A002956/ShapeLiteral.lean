import A002956.TransferCache
import Lean.Elab.Term

namespace A002956.Transfer
open Lean Elab Term

/- Expand a compact data literal to ordinary Cache.node, List.cons, Nat
and Int constructors. All guards are checked against those constructors
by the kernel. Nothing from the generator enters the proof as a premise. -/
private def polyLiteral (v : List String) : TermElabM Expr := do
  let mut xs := mkApp (mkConst ``List.nil [levelZero]) (mkConst ``Int)
  for s in v.reverse do
    let some z := s.toInt? | throwError "Invalid coefficient {s}"
    let a := match z with
      | .ofNat k => mkApp (mkConst ``Int.ofNat) (mkRawNatLit k)
      | .negSucc k => mkApp (mkConst ``Int.negSucc) (mkRawNatLit k)
    xs := mkApp3 (mkConst ``List.cons [levelZero]) (mkConst ``Int) a xs
  return xs

private def treeLiteral : ℕ → List String → TermElabM Expr
  | 0,_ => throwError "Tree too deep"
  | _+1,[] => pure (mkConst ``Cache.empty)
  | k+1,data => do
    let i := data.length / 2
    let key :: values := data[i]!.splitOn "," | throwError "Missing key"
    let some n := key.toNat? | throwError "Invalid cache key {key}"
    return mkApp4 (mkConst ``Cache.node) (mkRawNatLit n) (← polyLiteral values)
      (← treeLiteral k (data.take i)) (← treeLiteral k (data.drop (i+1)))

elab "cacheData% " s:str : term =>
  treeLiteral 24 (s.getString.splitOn ";")

end A002956.Transfer
