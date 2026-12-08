import A002956.CoefficientPoly
import A002956.ProfileRowExact

namespace A002956.Transfer
open Filter Finset

/-- Align all defect polynomials at q+7. -/
def combinedPoly (p : ℕ → List ℤ) : ℕ → List ℤ
  | 0 => []
  | b+1 => sumPoly (combinedPoly p b) (shiftPoly (7-b) (p b))

/-- Convert the sparse Newton input into the same dense basis. -/
def expectedPoly : List (ℤ × ℤ) → List ℤ
  | [] => []
  | (s,c)::t => sumPoly (shiftPoly (7-s).toNat [c]) (expectedPoly t)

/-- Padding with zeros handles arbitrary cancellation of trailing terms. -/
def rowCheck (g : ℕ) (p : ℕ → List ℤ) : Bool :=
  let u := combinedPoly p (maxDefect g+1)
  let v := expectedPoly (shiftNumerators g)
  decide (sumPoly u (shiftPoly v.length []) = sumPoly v (shiftPoly u.length []))

theorem eval_combinedPoly (p : ℕ → List ℤ) (f : ℕ → ℝ) (q B : ℕ) (hB : B≤8) :
    evalPoly f (q+7) (combinedPoly p B) = ∑ b ∈ range B, evalPoly f (q+b) (p b) := by
  induction B with
  | zero => simp [combinedPoly,evalPoly]
  | succ b ih =>
    rw [combinedPoly,eval_sumPoly,ih (by omega),eval_shiftPoly,if_pos (by omega),
      show q+7-(7-b)=q+b by omega,sum_range_succ]

theorem eval_single (f : ℕ → ℝ) (m : ℕ) (c : ℤ) :
    evalPoly f m [c] = (c:ℝ)*f m := by
  cases m <;> simp [evalPoly]

theorem eval_expectedPoly (f : ℕ → ℝ) {q : ℕ} (hq : 44≤q)
    (t : List (ℤ × ℤ)) (h : ∀ a ∈ t, -44 ≤ a.1 ∧ a.1 ≤ 7) :
    evalPoly f (q+7) (expectedPoly t) = Newton.applyShifts t f (q-44) := by
  induction t with
  | nil => simp [expectedPoly,evalPoly,Newton.applyShifts]
  | cons a t ih =>
    obtain ⟨s,c⟩ := a
    have hs : -44 ≤ s ∧ s ≤ 7 := h (s,c) List.mem_cons_self
    have ht := ih (fun a ha => h a (List.mem_cons_of_mem _ ha))
    rw [expectedPoly,eval_sumPoly,ht,eval_shiftPoly,if_pos (by omega),eval_single,
      show q+7-(7-s).toNat=q-44+(44+s).toNat by omega]
    simp only [Newton.applyShifts,List.map_cons,List.sum_cons]

set_option maxRecDepth 4096 in
theorem numerator_range {g : ℕ} (hg : 1 ≤ g) (hG : g ≤ 9) :
    ∀ a ∈ shiftNumerators g, -44 ≤ a.1 ∧ a.1 ≤ 7 := by
  interval_cases g <;> decide +kernel

theorem assemble_identity {g : ℕ} (hg : 1 ≤ g) (hG : g ≤ 9) (p : ℕ → List ℤ)
    (hp : ∀ b ≤ maxDefect g, ∀ᶠ q : ℕ in atTop,
      (ProfileRow.count g b q : ℝ) = evalPoly (partitionPart g) (q+b) (p b))
    (cert : rowCheck g p = true) : ProfileRow.Identity g := by
  have all : ∀ᶠ q : ℕ in atTop, ∀ b ∈ range (maxDefect g+1),
      (ProfileRow.count g b q : ℝ) = evalPoly (partitionPart g) (q+b) (p b) :=
    (Finset.eventually_all _).mpr fun b hb => hp b (Nat.le_of_lt_succ (mem_range.mp hb))
  unfold rowCheck at cert
  dsimp only at cert
  have eq := of_decide_eq_true cert
  have hB : maxDefect g+1 ≤ 8 := by unfold maxDefect; split_ifs <;> omega
  unfold ProfileRow.Identity
  filter_upwards [eventually_ge_atTop (44:ℕ),all] with q hq h
  have e := congrArg (evalPoly (partitionPart g) (q+7)) eq
  rw [eval_sumPoly,eval_sumPoly,eval_combinedPoly _ _ _ _ hB,
    eval_expectedPoly _ hq _ (numerator_range hg hG)] at e
  simp only [eval_shiftPoly,evalPoly,ite_self,add_zero] at e
  exact (sum_congr rfl h).trans e

end A002956.Transfer
