import A002956.LargePairLedgerBits

namespace A002956.ProfileRow
open Transfer
namespace LedgerEval
variable {g b : ℕ}

def trim (g w X : ℕ) := (X >>> (w*g)) <<< (w*g)

def fc (g b w c : ℕ) (next : ℕ → ℕ → ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0,m,X => next m X
  | k+1,m,X => next m X + if m < w ∨ readBits g X w c = true then 0
      else if m-w < w then (if m-w=0 then 1 else 0)
      else forceNat (fun n => forceNat (fc g b w c next k n)
        (pushBits g b w c X % 2^((n+1)*g))) (m-w)

def fs : List (Slot g b) → ℕ → ℕ → ℕ
  | [] => fun m _ => if m=0 then 1 else 0
  | i::L => fun m X => if m < i.1.val then (if m=0 then 1 else 0) else
      forceNat (fc g b i.1.val (i.2.val + (if i.1.val=0 then 0 else 1)) (fs L) (g+b) m)
        (if i.2.val=0 then trim g i.1.val X else X)

theorem trim_read (w a d X : ℕ) (h : w≤a) :
    readBits g (trim g w X) a d = readBits g X a d := by
  have hle : a*g+d%g ≥ w*g := (Nat.mul_le_mul_right g h).trans (Nat.le_add_right _ _)
  rw [readBits,trim,Nat.testBit_shiftLeft,Nat.testBit_shiftRight,decide_eq_true hle,
    Bool.true_and,Nat.add_sub_of_le hle]
  rfl

theorem clip_read [NeZero g] (a d X m : ℕ) (h : a≤m) :
    readBits g (X % 2^((m+1)*g)) a d = readBits g X a d := by
  have hlt : a*g+d%g < (m+1)*g := by
    have := Nat.mul_le_mul_right g h
    have := Nat.mod_lt d (NeZero.pos g)
    rw [Nat.add_mul,one_mul]; omega
  rw [readBits,Nat.testBit_mod_two_pow,decide_eq_true hlt,Bool.true_and]
  rfl

theorem fc_correct [NeZero g] (L : List (Slot g b)) (k w c m X : ℕ) (Y : Bits)
    (hl : ∀ i∈L, w ≤ i.1.val)
    (step : ∀ m X Y, m≤b → (∀ a d, w≤a → a≤m → readBits g X a d = Y a d) →
      fs L m X = sweep L m Y)
    (hm : m≤b) (hx : ∀ a d, w≤a → a≤m → readBits g X a d = Y a d) :
    fc g b w c (fs L) k m X = copies w c (sweep L) k m Y := by
  induction k generalizing m X Y with
  | zero => exact step m X Y hm hx
  | succ k ih =>
    rw [fc,copies,step m X Y hm hx]
    by_cases h : m<w
    · simp only [h,true_or,if_true]
    have hw := le_of_not_gt h
    rw [hx w c le_rfl hw]
    split
    · rfl
    · congr 1
      split
      · next hn =>
        have he := cutoff L (m-w) (push w c Y) (fun i hi => hn.trans_le (hl i hi))
        cases k <;> simp only [copies,hn,true_or,if_true,add_zero,he]
      · simp only [forceNat_eq]
        refine ih _ _ _ (by omega) ?_
        intro a d ha ha'
        rw [clip_read _ _ _ _ ha',push,pushBits_correct _ _ _ _ _ (by omega),
          hx a d ha (by omega),hx _ _ (by omega) (by omega)]

theorem fs_correct [NeZero g] (L : List (Slot g b)) (hl : Sorted L) :
    ∀ (w : ℕ), (∀ i∈L, w ≤ i.1.val) →
    ∀ m X Y, m≤b → (∀ a d, w≤a → a≤m → readBits g X a d = Y a d) →
      fs L m X = sweep L m Y := by
  induction L with
  | nil => intro _ _ _ _ _ _ _; rfl
  | cons i L ih =>
    obtain ⟨hi,hl⟩ := List.pairwise_cons.mp hl
    intro w hw m X Y hm hx
    simp only [fs,forceNat_eq]
    by_cases h : m < i.1.val
    · rw [if_pos h]
      symm; apply cutoff
      intro j hj
      rcases List.mem_cons.mp hj with rfl|hj
      · exact h
      · exact h.trans_le (hi j hj)
    · rw [if_neg h,sweep]
      apply fc_correct L _ _ _ _ _ _ hi (ih hl _ hi) hm
      intro a d ha hm'
      rw [← hx a d ((hw i (by simp)).trans ha) hm']
      split
      · exact trim_read _ _ _ _ ha
      · rfl

end LedgerEval
open LedgerEval

def ledgerFast (g b X : ℕ) : ℕ := fs (slots g b) b X

theorem ledgerFast_correct {g b : ℕ} [NeZero g] (X : ℕ) :
    ledgerFast g b X = ledgerCompute g b (readBits g X) :=
  fs_correct _ (sorted_slots g b) 0 (fun _ _ => Nat.zero_le _) b X (readBits g X)
    le_rfl (fun _ _ _ _ => rfl)

theorem ledgerFast_eq_bits {g b : ℕ} [NeZero g] (X : ℕ) :
    ledgerFast g b X = ledgerBits g b X :=
  (ledgerFast_correct X).trans (ledgerBits_correct X).symm

end A002956.ProfileRow
