import A002956.CoefficientPoly
import A002956.TransferBool
import A002956.LargePairLedgerBase

namespace A002956.Transfer
open ProfileRow Finset

/-- Reuse the preceding multiplicity when taking a discrete difference. -/
def chain (j : ℕ) (p : ℕ → List ℤ) : ℕ → List ℤ × List ℤ
  | 0 => let c := p 0; (c,c)
  | a+1 =>
    let prev := chain j p a
    let c := p (a+1)
    (sumPoly prev.1 (shiftPoly ((a+1)*j) (polyDiff c prev.2)),c)

theorem chain_spec (j : ℕ) (p : ℕ → List ℤ) (a : ℕ) :
    chain j p a = (combine j p a,p a) := by
  induction a with
  | zero => rfl
  | succ a ih => simp only [chain,combine,ih]

variable {g b : ℕ}

def rowRun (g b : ℕ) : List (Fin b × Fin g) → (ℕ → ℕ → Bool) → List ℤ
  | [], X => [(ledgerCompute g b X:ℤ)]
  | i::L, X =>
    if 0<b ∧ fullBool g b X = true then [] else
    (chain (i.1.val+1) (fun k =>
      rowRun g b L ((stepBool g b (i.1.val+1) i.2.val)^[k] X)) (b/(i.1.val+1))).1

def rowPoly (g b : ℕ) : List ℤ :=
  rowRun g b ((List.finRange b).product (List.finRange g)) (initialBool g)

def LedgerCorrect (g b : ℕ) : Prop :=
  ∀ {Y : ℕ → ZMod g → Prop} {X : ℕ → ℕ → Bool},
    (∀ m c : ℕ, X m c=true ↔ Y m (-(c:ZMod g))) → ledgerScore g b Y = (ledgerCompute g b X:ℝ)

noncomputable def runReal (g b : ℕ) (f : ℕ → ℝ) :=
  evaluate (fun i : Fin b × Fin g => i.1.val+1) (fun i => b/(i.1.val+1))
    (fun i => addPair b (i.1.val+1) (i.2.val : ZMod g)) (ledgerScore g b) f

theorem full_real (f : ℕ → ℝ) (L : List (Fin b × Fin g)) (Y : ℕ → ZMod g → Prop)
    (hb : 0<b) (h : ∀ c, Y b c) (m : ℕ) : runReal g b f L Y m = 0 := by
  induction L generalizing Y m with
  | nil => simp [runReal,evaluate,ledgerScore_full hb h]
  | cons i L ih =>
    let t := addPair b (i.1.val+1) (i.2.val:ZMod g)
    have ht (k : ℕ) : ∀ c, (t^[k] Y) b c := by
      induction k with
      | zero => exact h
      | succ k hf =>
        rw [Function.iterate_succ_apply']
        exact addPair_full _ _ hf
    unfold runReal at ih ⊢
    rw [evaluate,ih Y h,zero_add]
    apply sum_eq_zero
    intro k _
    split
    · rw [ih _ (ht (k+1)),ih _ (ht k),sub_zero]
    · rfl

theorem iterate_compat (j c k : ℕ) {X : ℕ → ℕ → Bool} {Y : ℕ → ZMod g → Prop}
    (h : ∀ m d : ℕ, X m d=true ↔ Y m (-(d:ZMod g))) :
    ∀ m d : ℕ, (stepBool g b j c)^[k] X m d = true ↔
      (addPair b j (c:ZMod g))^[k] Y m (-(d:ZMod g)) := by
  induction k with
  | zero => exact h
  | succ k ih =>
    simp only [Function.iterate_succ_apply']
    exact stepBool_correct b j c ih

theorem run_correct [NeZero g] (ok : LedgerCorrect g b) (f : ℕ → ℝ)
    (L : List (Fin b × Fin g)) {X : ℕ → ℕ → Bool} {Y : ℕ → ZMod g → Prop}
    (h : ∀ m c : ℕ, X m c = true ↔ Y m (-(c:ZMod g))) (m : ℕ) :
    runReal g b f L Y m = evalPoly f m (rowRun g b L X) := by
  induction L generalizing X Y m with
  | nil =>
    cases m <;> simp [runReal,evaluate,rowRun,evalPoly,ok h,mul_comm]
  | cons i L ih =>
    rw [rowRun]
    split
    · next hf => rw [full_real f _ _ hf.1 (fullBool_correct h hf.2),evalPoly]
    rw [chain_spec]
    dsimp only
    rw [eval_combine]
    unfold runReal at ih ⊢
    rw [evaluate,ih h]
    congr 1
    apply sum_congr rfl
    intro k _
    have hh (n : ℕ) := iterate_compat (b:=b) (i.1.val+1) i.2.val n h
    rw [ih (hh (k+1)),ih (hh k)]

theorem rowPoly_conditional (g b m : ℕ) [NeZero g] (f : ℕ → ℝ) (ok : LedgerCorrect g b) :
    evaluate (fun i : Fin b × Fin g => i.1.val+1) (fun i => b/(i.1.val+1))
      (fun i => addPair b (i.1.val+1) (i.2.val : ZMod g)) (ledgerScore g b) f
      ((List.finRange b).product (List.finRange g)) (fun n r => n=0 ∧ r=0) m =
    evalPoly f m (rowPoly g b) :=
  run_correct ok f _ (Y:=fun n r => n=0 ∧ r=0) (initialBool_correct g) m

end A002956.Transfer
