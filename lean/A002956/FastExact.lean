import A002956.DeepExact

namespace A002956.FastExact

/-- The rotation is clipped by the following AND. No wide mask or
division is needed in the inner loop. -/
def rotate (n i H : ℕ) := (H >>> i) ||| (H <<< (n-i))

/-- Subtract the appended label from the closing residue. -/
def lower (n c i : ℕ) := if i ≤ c then c-i else n+c-i

def start (n : ℕ) := (1 <<< n)-2

variable {n : ℕ}

/-- H is the global set of labels which can be appended safely. -/
def Holes (v : Counts n) (H : ℕ) : Prop :=
  ∀ j : ℕ, H.testBit j = true ↔ j < n ∧ ¬ blocked v j

/-- D is the set of legal children for the current descending search. -/
def Prefix (H D r : ℕ) : Prop :=
  ∀ j : ℕ, D.testBit j = true ↔ j < r ∧ H.testBit j = true

theorem start_ok (hn : 0<n) : Holes (0 : Counts n) (start n) := by
  intro j
  have h := DeepExact.initial_mask hn j
  rw [start,Nat.shiftLeft_eq,one_mul,show (2:ℕ) = 1+1 from rfl]
  rw [Nat.testBit_two_pow_sub_succ (Nat.one_lt_two_pow hn.ne'),Bool.and_eq_true,decide_eq_true_eq]
  cases hh : Nat.testBit 1 j <;> simp only [hh,Bool.false_eq_true,Bool.true_eq_false,Bool.not_true,Bool.not_false] at h ⊢ <;> tauto

theorem advance {v : Counts n} {H : ℕ} (h : Holes v H) (i : Fin n) :
    Holes (v+oneCopy i) (H &&& rotate n i.val H) := by
  intro j
  rw [Nat.testBit_and,Bool.and_eq_true,h,blocked_insert,not_or]
  by_cases hj : j<n
  · rw [rotate,Nat.testBit_or,Nat.testBit_shiftRight,Nat.testBit_shiftLeft,Bool.or_eq_true,
      Bool.and_eq_true,decide_eq_true_eq,h,h]
    have hi := i.isLt
    by_cases ht : i.val+j<n
    · have hh : ¬j≥n-i.val := by omega
      simp [ht,hj,hh,Nat.cast_add,add_comm (↑i.val : ZMod n)]
    · have hh : j≥n-i.val := by omega
      have hl : j-(n-i.val)<n := by omega
      have he : (↑(j-(n-i.val):ℕ):ZMod n) = (j:ZMod n)+i.val := by
        rw [←Nat.cast_add,show j+i.val=j-(n-i.val)+n by omega,Nat.cast_add,
          ZMod.natCast_self,add_zero]
      simp only [ht,hj,hh,hl,true_and,false_and,false_or,he]
  · simp [hj]

theorem lower_ok [NeZero n] (a : ZMod n) (i : Fin n) :
    lower n a.val i.val = (a - (i.val : ZMod n)).val := by
  have hi := i.isLt
  have ha := ZMod.val_lt a
  unfold lower
  split
  · next h =>
    rw [ZMod.val_sub (by rwa [ZMod.val_natCast_of_lt hi]),ZMod.val_natCast_of_lt hi]
  · next h =>
    have hlt : n + a.val - i.val < n := by omega
    simpa only [Nat.cast_sub (show i.val ≤ n+a.val by omega),Nat.cast_add,
      ZMod.natCast_self,zero_add,ZMod.natCast_zmod_val] using (ZMod.val_natCast_of_lt hlt).symm

theorem high {D : ℕ} (hd : D ≠ 0) : D.testBit D.log2 = true := by
  have hp := Nat.log2_self_le hd
  have ht : D < 2^(D.log2+1) := Nat.lt_log2_self
  rw [pow_succ] at ht
  have hl : D - 2^D.log2 < 2^D.log2 := by omega
  have he := Nat.testBit_two_pow_add_eq (D-2^D.log2) D.log2
  rw [Nat.add_sub_of_le hp,Nat.testBit_lt_two_pow hl] at he
  exact he

theorem above {D j : ℕ} (hj : D.log2 < j) : D.testBit j = false := by
  by_cases hd : D=0
  · simp [hd]
  · exact Nat.testBit_lt_two_pow ((Nat.log2_lt hd).mp hj)

theorem skip {H D r : ℕ} (h : Prefix H D r) (hd : D ≠ 0) :
    Prefix H (D ^^^ (1 <<< D.log2)) D.log2 := by
  intro j
  have hu := ((h _).mp (high hd)).1
  rw [Nat.shiftLeft_eq,one_mul,Nat.testBit_xor,Nat.testBit_two_pow]
  rcases lt_trichotomy j D.log2 with hl|he|hg
  · simp [hl.ne',hl,h j,hl.trans hu]
  · subst j; simp [high hd]
  · simp [hg.ne,above hg,not_lt_of_ge hg.le]

theorem descend {H D r : ℕ} (h : Prefix H D r) (hd : D ≠ 0) (R : ℕ) :
    Prefix (H &&& R) (D &&& R) (D.log2+1) := by
  intro j
  have hu := ((h _).mp (high hd)).1
  by_cases hl : j<D.log2+1
  · simp only [Nat.testBit_and,Bool.and_eq_true,h j,hl,show j<r by omega,true_and]
  · simp [hl,above (show D.log2<j by omega)]

end A002956.FastExact

/-!
# Branching only on legal extensions

The global mask `H` contains the legal labels. The mask `D` restricts these
to labels still under consideration in a descending search. Each internal
node has exactly two children, both at a legal label. A leaf is reached
immediately when `D` is empty. We keep the closing residue directly.

The same traversal can either count atoms or charge one unit for each
call. The invocation identity counts calls, not bit-operation costs.
-/

namespace A002956.FastExact
open DeepPointed
open DeepExact (Highest Tail)

@[specialize] def walk (leaf : ℕ → ℕ → ℕ) (fee n : ℕ) :
    ℕ → ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, _, _ => 0
  | k+1, m, c, H, D =>
    if D = 0 then leaf m c else
      let j := D.log2
      let R := rotate n j H
      walk leaf fee n k m c H (D ^^^ (1 <<< j)) +
        walk leaf fee n k (max m j) (lower n c j) (H &&& R) (D &&& R) + fee

def run (leaf : ℕ → ℕ → ℕ) (fee n : ℕ) : ℕ :=
  walk leaf fee n (2*n) 0 0 (start n) (start n)

def compute (n : ℕ) := run (fun m c => if m ≤ c then 1 else 0) 0 n

def invocations (n : ℕ) := run (fun _ _ => 1) 1 n

variable {n : ℕ}

/-- Discard a whole interval of blocked labels without changing the possible tails. -/
theorem trim (P : Counts n → Prop) {v : Counts n} (hv : ZeroFree v)
    {s r : ℕ} (hr : r≤n) (hs : s≤r) (hb : ∀ j : ℕ, s≤j → j<r → blocked v j) :
    Nat.card (Tail P v r) = Nat.card (Tail P v s) := by
  induction r with
  | zero => rw [Nat.eq_zero_of_le_zero hs]
  | succ r ih =>
    rcases hs.eq_or_lt with e|lt
    · rw [e]
    let i : Fin n := ⟨r,hr⟩
    have he : Nat.card (Tail P v (r+1)) =
        Nat.card (Tail P v r) + Nat.card (Tail P (v+oneCopy i) (r+1)) :=
      DeepExact.recursive P v i
    rw [he,DeepExact.no_branch P hv i (hb r (by omega) (Nat.lt_succ_self _)),add_zero]
    exact ih (by omega) (by omega) (fun j hj hjr => hb j hj (by omega))

theorem absent {v : Counts n} {H D r : ℕ} (hH : Holes v H)
    (hD : Prefix H D r) (hr : r≤n) {j : ℕ} (hj : j<r) (h0 : D.testBit j = false) :
    blocked v j := by
  by_contra he
  have ht := (hD j).mpr ⟨hj,(hH j).mpr ⟨hj.trans_le hr,he⟩⟩
  simp [ht] at h0

theorem walk_correct (hn : 0<n) (P : Counts n → Prop) (leaf : ℕ → ℕ → ℕ) (fee : ℕ)
    (yes : ∀ (v : Counts n) (m : ℕ), Highest v m → P v →
      leaf m (-(weight v : ZMod n)).val = 1)
    (no : ∀ (v : Counts n) (m : ℕ), Highest v m → ¬ P v →
      leaf m (-(weight v : ZMod n)).val + fee = 0)
    (k r : ℕ) (v : Counts n) (m H D : ℕ)
    (hr : r≤n) (hv : ZeroFree v) (hm : Highest v m) (hH : Holes v H)
    (hD : Prefix H D r) (fuel : n+r≤k+∑ j, v j) :
    walk leaf fee n k m (-(weight v : ZMod n)).val H D + fee =
      (1+fee) * Nat.card (Tail P v r) := by
  induction k generalizing r v m H D with
  | zero =>
    have hl := length_lt hn hv
    omega
  | succ k ih =>
    rw [walk]
    by_cases hd : D=0
    · rw [if_pos hd,trim P hv hr (Nat.zero_le r)
        (fun j _ hj => absent hH hD hr hj (by simp [hd]))]
      by_cases hp : P v
      · rw [DeepExact.empty_yes P hv hp,yes v m hm hp,mul_one]
      · rw [DeepExact.empty_no P hp,no v m hm hp,mul_zero]
    · rw [if_neg hd]
      have ht := (hD _).mp (high hd)
      have ht' := ht.1
      let i : Fin n := ⟨D.log2,ht'.trans_le hr⟩
      let R := rotate n i.val H
      have he := trim P hv hr (show D.log2+1 ≤ r from ht')
        (fun j hj hjr => absent hH hD hr hjr (above hj))
      have hs := ih i.val v m H (D ^^^ (1 <<< i.val)) (le_of_lt i.isLt) hv hm hH
        (skip hD hd) (by dsimp [i]; omega)
      have hv' : ZeroFree (v+oneCopy i) :=
        (zeroFree_insert hv i).mpr ((hH _).mp ht.2).2
      have hu := ih (i.val+1) (v+oneCopy i) (max m i.val) (H &&& R) (D &&& R)
        i.isLt hv' (DeepExact.highest_step hm i) (advance hH i) (descend hD hd R)
        (by rw [DeepExact.length_insert]; dsimp [i]; omega)
      letI : NeZero n := ⟨hn.ne'⟩
      have hc : lower n (-(weight v : ZMod n)).val i.val =
          (-(weight (v+oneCopy i) : ZMod n)).val := by
        rw [lower_ok,weight_add,weight_oneCopy,Nat.cast_add,neg_add,sub_eq_add_neg]
      rw [← hc] at hu
      rw [he,DeepExact.recursive P v i,mul_add,← hs,← hu]
      dsimp [i,R]
      omega

theorem run_correct (hn : 0<n) (P : Counts n → Prop) (leaf : ℕ → ℕ → ℕ) (fee : ℕ)
    (yes : ∀ (v : Counts n) (m : ℕ), Highest v m → P v →
      leaf m (-(weight v : ZMod n)).val = 1)
    (no : ∀ (v : Counts n) (m : ℕ), Highest v m → ¬ P v →
      leaf m (-(weight v : ZMod n)).val + fee = 0) :
    run leaf fee n + fee = (1+fee) * Nat.card {v : Counts n // ZeroFree v ∧ P v} := by
  have hv : ZeroFree (0 : Counts n) := fun w hw _ =>
    le_antisymm hw (fun _ => Nat.zero_le _)
  have hm : Highest (0 : Counts n) 0 := by intro t; simp
  have hd : Prefix (start n) (start n) n :=
    fun j => ⟨fun h => ⟨((start_ok hn j).mp h).1,h⟩,And.right⟩
  have h := walk_correct hn P leaf fee yes no (2*n) n 0 0 (start n) (start n) le_rfl hv hm
    (start_ok hn) hd (by simp; omega)
  have e : Tail P (0 : Counts n) n = {v : Counts n // ZeroFree v ∧ P v} := by
    unfold Tail
    congr 1
    funext w
    simp [show ∀ i : Fin n, ¬(n ≤ i.val) from fun i => not_le.mpr i.isLt]
  rw [e] at h
  simpa only [run,show weight (0 : Counts n) = 0 by simp [weight],Nat.cast_zero,neg_zero,
    ZMod.val_zero] using h

theorem correct (hn : 0<n) : compute n = a n := by
  have h := run_correct hn Largest (fun m c => if m≤c then 1 else 0) 0
    (fun v m hm hp => if_pos ((hm _).mpr hp))
    (fun v m hm hp => by dsimp; rw [if_neg (mt (hm _).mp hp)])
  rw [largest_count hn]
  simpa [compute] using h

theorem invocations_eq (hn : 0<n) :
    invocations n + 1 = 2 * Nat.card {v : Counts n // ZeroFree v} := by
  have h := run_correct hn (fun _ => True) (fun _ _ => 1) 1
    (fun _ _ _ _ => rfl) (fun _ _ _ hp => (hp trivial).elim)
  simpa [invocations] using h

def vectorCount (n : ℕ) := compute (n+1)-1

theorem vectorCount_eq (n : ℕ) : vectorCount n = a (n+1)-1 := by
  rw [vectorCount,correct (Nat.succ_pos _)]

end A002956.FastExact
