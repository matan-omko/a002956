import WindowHorner

namespace A002956.Correction
noncomputable section
open Finset Shear Polynomial
open scoped Classical
variable {m n g b : ℕ}

theorem eval_test (f : ℕ → ℝ) (k : ℕ) (l : List ℤ) :
    testPoly (fun i => if i ≤ k then f (k-i) else 0) (Cubic.horner X l) =
      Transfer.evalPoly f k l := by
  induction l generalizing k with
  | nil => simp [Cubic.horner,Transfer.evalPoly]
  | cons a l ih =>
    let F := fun i => if i ≤ k then f (k-i) else 0
    have hc : testPoly F (a:ℝ[X]) = (a:ℝ)*f k := by
      simpa [F] using test_mono F (a:ℝ) 0
    have hs := test_shift F 1 (Cubic.horner X l)
    rw [pow_one] at hs
    rw [Cubic.horner,map_add,hc,hs]
    cases k with
    | zero =>
      have hz : testPoly (fun _ => 0) = 0 := by
        ext p
        simp [testPoly]
      simp [F,Transfer.evalPoly,hz]
    | succ k =>
      simpa [F,Transfer.evalPoly,Nat.add_comm 1] using
        congrArg (fun z : ℝ => (a:ℝ)*f (k+1)+z) (ih k)

theorem signed_eval (P : ℕ → ℕ → ℝ) (hn : m^2 ≤ n) (hg : g ∈ rows m n)
    (hb : b ∈ defects m g) :
    signedDefect P n g b = Transfer.evalPoly (P g) (n/g+b) (Transfer.rowPoly g b) := by
  letI : NeZero g := ⟨(row_mem hg).1.ne'⟩
  rw [← eval_test,test_signed,signedDefect]
  apply sum_congr rfl
  intro w _
  by_cases hw : sign w = 0
  · simp [hw]
  · rw [if_pos (le_trans (no_underflow hn hg hb w hw) (Nat.le_add_right _ _))]

end
end A002956.Correction
