import A002956.LargePairLedger
import A002956.TransferBits

namespace A002956.ProfileRow
open Transfer
namespace LedgerEval
variable {g b : ℕ}

def forceNat {α : Type} (f : ℕ → α) : ℕ → α
  | 0 => f 0
  | k+1 => f (k+1)

theorem forceNat_eq {α : Type} (f : ℕ → α) (x : ℕ) : forceNat f x = f x := by
  cases x <;> rfl

def bc (g b w c : ℕ) (next : ℕ → ℕ → ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0,m,X => next m X
  | k+1,m,X => next m X + if m < w ∨ readBits g X w c = true then 0
      else forceNat (fun n => forceNat (bc g b w c next k n) (pushBits g b w c X)) (m-w)

def bs : List (Slot g b) → ℕ → ℕ → ℕ
  | [] => fun m _ => if m=0 then 1 else 0
  | i::L => fun m X => if m < i.1.val then (if m=0 then 1 else 0) else
      bc g b i.1.val (i.2.val + (if i.1.val=0 then 0 else 1)) (bs L) (g+b) m X

def Sorted (L : List (Slot g b)) := L.Pairwise (fun a c => a.1.val ≤ c.1.val)

theorem cutoff (L : List (Slot g b)) (m : ℕ) (X : Bits) (h : ∀ j∈L, m < j.1.val) :
    sweep L m X = (if m=0 then 1 else 0) := by
  induction L with
  | nil => rfl
  | cons i L ih =>
    have hw := h i (by simp)
    rw [sweep]
    have he := ih (fun j hj => h j (List.mem_cons_of_mem _ hj))
    cases hk : g+b <;> simp only [copies,hw,true_or,if_true,add_zero,he]

theorem bc_correct
    (hp : ∀ w c X m d : ℕ, m+w≤b → readBits g (pushBits g b w c X) m d =
      (readBits g X m d || readBits g X (m+w) (d+c)))
    (L : List (Slot g b))
    (step : ∀ m X Y, m≤b → (∀ a d, a≤m → readBits g X a d = Y a d) →
      bs L m X = sweep L m Y)
    (k w c m X : ℕ) (Y : Bits) (hm : m≤b)
    (hx : ∀ a d, a≤m → readBits g X a d = Y a d) :
    bc g b w c (bs L) k m X = copies w c (sweep L) k m Y := by
  induction k generalizing m X Y with
  | zero => exact step m X Y hm hx
  | succ k ih =>
    rw [bc,copies,step m X Y hm hx]
    by_cases h : m<w
    · simp only [h,true_or,if_true]
    have hw := le_of_not_gt h
    rw [hx w c hw]
    split
    · rfl
    · simp only [forceNat_eq]
      congr 1
      refine ih _ _ _ (by omega) ?_
      intro a d ha
      rw [push,hp _ _ _ _ _ (by omega),hx a d (by omega),hx _ _ (by omega)]

theorem bs_correct
    (hp : ∀ w c X m d : ℕ, m+w≤b → readBits g (pushBits g b w c X) m d =
      (readBits g X m d || readBits g X (m+w) (d+c)))
    (L : List (Slot g b)) (hl : Sorted L) :
    ∀ m X Y, m≤b → (∀ a d, a≤m → readBits g X a d = Y a d) →
      bs L m X = sweep L m Y := by
  induction L with
  | nil => intro _ _ _ _ _; rfl
  | cons i L ih =>
    obtain ⟨hi,hl⟩ := List.pairwise_cons.mp hl
    intro m X Y hm hx
    simp only [bs]
    split
    · next h =>
      symm; apply cutoff
      intro j hj
      rcases List.mem_cons.mp hj with rfl|hj
      · exact h
      · exact h.trans_le (hi j hj)
    · rw [sweep]
      exact bc_correct hp L (ih hl) _ _ _ _ _ _ hm hx

theorem sorted_slots (g b : ℕ) : Sorted (slots g b) := by
  change List.Pairwise _ ((List.finRange (b+1)).flatMap
    (fun i => (List.finRange g).map (Prod.mk i)))
  rw [List.pairwise_flatMap]
  constructor
  · intro i _
    rw [List.pairwise_map]
    exact (List.pairwise_le_finRange _).imp (fun _ => le_rfl)
  · apply (List.pairwise_le_finRange _).imp
    intro a c h x hx y hy
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp hx
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp hy
    exact h

end LedgerEval
open LedgerEval
def ledgerBits (g b X : ℕ) : ℕ := bs (slots g b) b X

theorem ledgerBits_conditional {g b : ℕ}
    (hp : ∀ w c X m d : ℕ, m+w≤b → readBits g (pushBits g b w c X) m d =
      (readBits g X m d || readBits g X (m+w) (d+c)))
    (X : ℕ) : ledgerBits g b X = ledgerCompute g b (readBits g X) :=
  bs_correct hp _ (sorted_slots g b) b X (readBits g X) le_rfl (fun _ _ _ => rfl)

theorem ledgerBits_correct {g b : ℕ} [NeZero g] (X : ℕ) :
    ledgerBits g b X = ledgerCompute g b (readBits g X) :=
  ledgerBits_conditional pushBits_correct X

end A002956.ProfileRow
