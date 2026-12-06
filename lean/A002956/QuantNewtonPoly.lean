import A002956.DeepProfileOrder
import Mathlib.Data.List.ProdSigma

namespace A002956.Explicit
open Transfer ProfileRow DeepProfile

variable {g b q d : ℕ}

namespace Poly
open LedgerEval

private theorem copies_le {w c : ℕ} {next : ℕ → Bits → ℕ} {U : ℕ}
    (h : ∀ m X, next m X ≤ U) (k m : ℕ) (X : Bits) :
    copies w c next k m X ≤ (k+1)*U := by
  induction k generalizing m X with
  | zero => simpa [copies] using h m X
  | succ k ih =>
    rw [copies, Nat.succ_mul]
    split
    · have := h m X
      omega
    · exact (Nat.add_le_add (h m X) (ih _ _)).trans_eq (Nat.add_comm _ _)

private theorem sweep_le (L : List (Slot g b)) (m : ℕ) (X : Bits) :
    sweep L m X ≤ (g+b+1)^L.length := by
  induction L generalizing m X with
  | nil => simp [sweep]; split <;> omega
  | cons i L ih =>
    rw [sweep,List.length_cons,pow_succ']
    exact copies_le ih _ _ _

private theorem ledger_le (hg9 : g ≤ 9) (hb : b ≤ 7) (X : Bits) :
    ledgerCompute g b X ≤ 17^72 := by
  refine (sweep_le (slots g b) b X).trans ?_
  have h : (slots g b).length ≤ 72 := by
    simp [slots,List.length_product]
    nlinarith
  exact (Nat.pow_le_pow_left (by omega : g+b+1 ≤ 17) _).trans
    (Nat.pow_le_pow_right (by decide) h)

def size (l : List ℤ) := (l.map Int.natAbs).sum

private theorem plus (u v : List ℤ) :
    (sumPoly u v).length ≤ max u.length v.length ∧
    size (sumPoly u v) ≤ size u + size v := by
  induction u generalizing v with
  | nil => simp [size,sumPoly]
  | cons a u ih =>
    cases v with
    | nil => simp [size,sumPoly]
    | cons b v =>
      have h := ih v
      have h' := Int.natAbs_add_le a b
      simp only [sumPoly,List.length_cons,size,List.map_cons,List.sum_cons] at h ⊢
      omega

private theorem minus (u v : List ℤ) :
    (polyDiff u v).length ≤ max u.length v.length ∧
    size (polyDiff u v) ≤ size u + size v := by
  have h := plus u (v.map Neg.neg)
  simpa [polyDiff,size,Function.comp_def] using h

private theorem shift (u : List ℤ) (a : ℕ) :
    (shiftPoly a u).length = a+u.length ∧ size (shiftPoly a u) = size u := by
  simp [shiftPoly,size]

private theorem combine_le {j B D : ℕ} {p : ℕ → List ℤ}
    (h : ∀ k, (p k).length ≤ D ∧ size (p k) ≤ B) (a : ℕ) :
    (Transfer.combine j p a).length ≤ D + a*j ∧ size (Transfer.combine j p a) ≤ (2*a+1)*B := by
  induction a with
  | zero => simpa [Transfer.combine] using h 0
  | succ a ih =>
    have h1 := minus (p (a+1)) (p a)
    have h2 := shift (polyDiff (p (a+1)) (p a)) ((a+1)*j)
    have h3 := plus (Transfer.combine j p a) (shiftPoly ((a+1)*j) (polyDiff (p (a+1)) (p a)))
    have hs := h (a+1)
    have ht := h a
    have h4 : (2*(a+1)+1)*B = (2*a+1)*B + B + B := by ring
    rw [Transfer.combine]
    have h5 : (a+1)*j = a*j+j := by ring
    omega

private theorem run_le (hg9 : g ≤ 9) (hb : b ≤ 7) (L : List (Fin b × Fin g)) (X : Bits) :
    (rowRun g b L X).length ≤ 1+7*L.length ∧
    size (rowRun g b L X) ≤ 15^L.length * 17^72 := by
  induction L generalizing X with
  | nil => simpa [rowRun,size] using ledger_le hg9 hb X
  | cons i L ih =>
    rw [rowRun]
    split
    · simp [size]
    rw [chain_spec]
    dsimp only
    let j := i.1.val + 1
    let p := fun k : ℕ => rowRun g b L ((stepBool g b j i.2.val)^[k] X)
    have h := combine_le (j:=j) (p:=p) (fun k => ih _) (b/j)
    have h1 : b/j*j ≤ 7 := (Nat.div_mul_le_self b j).trans hb
    have h2 : b/j ≤ 7 := (Nat.div_le_self b j).trans hb
    rw [List.length_cons,pow_succ',mul_assoc]
    exact ⟨h.1.trans (by omega), h.2.trans (Nat.mul_le_mul_right _ (by omega))⟩

theorem row_le (hg9 : g ≤ 9) (hb : b ≤ 7) :
    (rowPoly g b).length ≤ 1000 ∧ size (rowPoly g b) ≤ 15^63 * 17^72 := by
  let L := (List.finRange b) ×ˢ (List.finRange g)
  have hl : L.length ≤ 63 := by simp [L,List.length_product]; nlinarith
  have h := run_le hg9 hb L (initialBool g)
  exact ⟨h.1.trans (by omega),h.2.trans (Nat.mul_le_mul_right _
    (Nat.pow_le_pow_right (by decide) hl))⟩

end Poly

theorem row_length (_hg : 0 < g) (hg9 : g ≤ 9) (hb : b ≤ 7) :
    (rowPoly g b).length ≤ 1000 := (Poly.row_le hg9 hb).1

end A002956.Explicit
