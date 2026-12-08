import A002956.CoefficientTransfer

namespace A002956.Transfer

def sumPoly : List ℤ → List ℤ → List ℤ
  | [], v => v
  | u, [] => u
  | a::u, b::v => (a+b)::sumPoly u v

def shiftPoly (d : ℕ) (u : List ℤ) : List ℤ := List.replicate d 0 ++ u

noncomputable def evalPoly (f : ℕ → ℝ) : ℕ → List ℤ → ℝ
  | _, [] => 0
  | 0, a::_ => a * f 0
  | m+1, a::v => a * f (m+1) + evalPoly f m v

theorem eval_sumPoly (f : ℕ → ℝ) (m : ℕ) (u v : List ℤ) :
    evalPoly f m (sumPoly u v) = evalPoly f m u + evalPoly f m v := by
  induction u generalizing v m with
  | nil => simp [sumPoly,evalPoly]
  | cons a u ih =>
    cases v with
    | nil => simp [sumPoly,evalPoly]
    | cons b v =>
      cases m <;> simp [sumPoly,evalPoly,ih,add_mul]; ring

theorem eval_shiftPoly (f : ℕ → ℝ) (m d : ℕ) (u : List ℤ) :
    evalPoly f m (shiftPoly d u) = if d ≤ m then evalPoly f (m-d) u else 0 := by
  unfold shiftPoly
  induction d generalizing m with
  | zero => simp
  | succ d ih =>
    cases m <;> simp [List.replicate_succ,evalPoly,ih,Nat.succ_sub_succ_eq_sub]

theorem eval_negPoly (f : ℕ → ℝ) (m : ℕ) (v : List ℤ) :
    evalPoly f m (v.map Neg.neg) = -evalPoly f m v := by
  induction v generalizing m with
  | nil => simp [evalPoly]
  | cons a v ih => cases m <;> simp [evalPoly,ih,neg_add,add_comm]

def polyDiff (u v : List ℤ) := sumPoly u (v.map Neg.neg)

theorem eval_diff (f : ℕ → ℝ) (m : ℕ) (u v : List ℤ) :
    evalPoly f m (polyDiff u v) = evalPoly f m u - evalPoly f m v := by
  rw [polyDiff,eval_sumPoly,eval_negPoly,sub_eq_add_neg]

/-- Clear one geometric factor by grouping differences of consecutive
multiplicities. The result acts on any sequence, even at low mass. -/
def combine (j : ℕ) (p : ℕ → List ℤ) : ℕ → List ℤ
  | 0 => p 0
  | a+1 => sumPoly (combine j p a) (shiftPoly ((a+1)*j) (polyDiff (p (a+1)) (p a)))

theorem eval_combine (f : ℕ → ℝ) (m j : ℕ) (p : ℕ → List ℤ) (a : ℕ) :
    evalPoly f m (combine j p a) =
      evalPoly f m (p 0) + ∑ k ∈ Finset.range a, if (k+1)*j≤m then
        evalPoly f (m-(k+1)*j) (p (k+1)) - evalPoly f (m-(k+1)*j) (p k) else 0 := by
  induction a with
  | zero => simp [combine]
  | succ a ih =>
    rw [combine,eval_sumPoly,eval_shiftPoly,eval_diff,ih,Finset.sum_range_succ,add_assoc]

end A002956.Transfer
