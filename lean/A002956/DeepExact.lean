import A002956.KernelCount
import A002956.DeepPointed

namespace A002956.DeepExact

/-- Bit j records whether appending j would create a nonempty zero sum.
The n-bit right rotation moves the old bit at j+r to j. -/
def step (n r B : ℕ) : ℕ :=
  (B ||| (B >>> r) ||| (B <<< (n-r))) % (2^n)

/-- Descending multiplicity recursion. The state stores the remaining
index bound, the largest chosen label, the weight modulo n, and the mask. -/
def walk (n : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, _, _ => 0
  | _+1, 0, m, w, _ => if m≤(n-w)%n then 1 else 0
  | k+1, r+1, m, w, B =>
      walk n k r m w B +
      if B.testBit r then 0 else walk n k (r+1) (max m r) ((w+r)%n) (step n r B)

/-- The initial mask contains only bit zero. Each branch either decreases
the index bound or inserts a term, so 2n steps suffice. -/
def compute (n : ℕ) : ℕ := walk n (2*n) n 0 0 1

variable {n : ℕ}

def Mask (v : Counts n) (B : ℕ) : Prop :=
  ∀ j : ℕ, B.testBit j = true ↔ j<n ∧ blocked v j

theorem initial_mask (hn : 0<n) : Mask (0 : Counts n) 1 := by
  intro j
  rw [Nat.testBit_one_eq_true_iff_self_eq_zero]
  constructor
  · rintro rfl
    exact ⟨hn,0,le_rfl,by simp [weight]⟩
  · rintro ⟨hj,w,hw,he⟩
    have e := le_antisymm hw (show (0 : Counts n)≤w from fun _ => Nat.zero_le _)
    have hx : (j:ZMod n)=0 := by simpa [e,weight,eq_comm] using he
    have hd := (ZMod.natCast_zmod_eq_zero_iff_dvd _ _).mp hx
    exact (Nat.eq_zero_of_dvd_of_lt hd hj)

theorem mask_step {v : Counts n} {B : ℕ} (h : Mask v B) (i : Fin n) :
    Mask (v + oneCopy i) (step n i.val B) := by
  intro j
  rw [step,Nat.testBit_mod_two_pow,Bool.and_eq_true,decide_eq_true_eq,
    Nat.testBit_or,Nat.testBit_or,Nat.testBit_shiftRight,Nat.testBit_shiftLeft,
    Bool.or_eq_true,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,
    h,h,h,blocked_insert]
  refine and_congr_right fun hj => ?_
  have hi := i.isLt
  by_cases ht : i.val+j<n
  · have hh : ¬ j≥n-i.val := by omega
    simp only [ht,hj,hh,true_and,false_and,or_false,Nat.cast_add,
      add_comm (↑i.val : ZMod n)]
  · have hh : j≥n-i.val := by omega
    have hl : j-(n-i.val)<n := by omega
    have he : (↑(j-(n-i.val):ℕ):ZMod n) = (j:ZMod n)+i.val := by
      rw [←Nat.cast_add,show j+i.val=j-(n-i.val)+n by omega,Nat.cast_add,
        ZMod.natCast_self,add_zero]
    simp only [ht,hj,hh,hl,true_and,false_and,or_false,he]

/-- The stored maximum exactly tests every upper bound on the support. -/
def Highest (v : Counts n) (m : ℕ) : Prop :=
  ∀ t : ℕ, m≤t ↔ ∀ i : Fin n, v i ≠ 0 → i.val≤t

theorem highest_step {v : Counts n} {m : ℕ} (h : Highest v m) (i : Fin n) :
    Highest (v+oneCopy i) (max m i.val) := by
  intro t
  rw [max_le_iff,h]
  constructor
  · rintro ⟨hs,hi⟩ j hj
    by_cases he : j=i
    · exact he ▸ hi
    exact hs j (by simpa [oneCopy,Pi.single_eq_of_ne he] using hj)
  · intro hs
    exact ⟨fun j hj => hs j (by simp [hj]),hs i (by simp [oneCopy])⟩

end A002956.DeepExact

namespace A002956.DeepExact
noncomputable section

variable {n : ℕ} (P : Counts n → Prop)

/-- Allowed continuations live below r. The terminal predicate P sees the
full final multiset, so it may depend on both weight and support. -/
abbrev Tail (v : Counts n) (r : ℕ) :=
  {w : Counts n // ZeroFree (v+w) ∧ (∀ j : Fin n, r ≤ j.val → w j=0) ∧ P (v+w)}

theorem finite_tail (hn : 0<n) (v : Counts n) (r : ℕ) : Finite (Tail P v r) := by
  letI := KernelCount.finite_tail hn v r
  let f : Tail P v r → KernelCount.Tail v r := fun w =>
    ⟨w.val,w.property.1,w.property.2.1⟩
  exact Finite.of_injective f (fun _ _ e => Subtype.ext (congrArg (fun w : KernelCount.Tail v r => w.val) e))

theorem empty_yes {v : Counts n} (hv : ZeroFree v) (hp : P v) : Nat.card (Tail P v 0) = 1 := by
  let z : Tail P v 0 := ⟨0,by simp [hv,hp]⟩
  have he : ∀ w : Tail P v 0, w=z :=
    fun w => Subtype.ext (funext fun j => w.property.2.1 j (Nat.zero_le _))
  exact Nat.card_eq_one_iff_unique.mpr ⟨⟨fun a b => (he a).trans (he b).symm⟩,⟨z⟩⟩

theorem empty_no {v : Counts n} (hp : ¬P v) : Nat.card (Tail P v 0) = 0 := by
  haveI : IsEmpty (Tail P v 0) := by
    constructor
    intro w
    have he : w.val = 0 := funext fun j => w.property.2.1 j (Nat.zero_le _)
    exact hp (by simpa only [he,add_zero] using w.property.2.2)
  simp

def combine (v : Counts n) (i : Fin n) :
    Tail P v i.val ⊕ Tail P (v + oneCopy i) (i.val+1) → Tail P v (i.val+1)
  | .inl w => ⟨w.val,w.property.1,fun j hj => w.property.2.1 j (by omega),w.property.2.2⟩
  | .inr w => ⟨w.val+oneCopy i,by
      rw [← add_assoc,add_right_comm]
      exact w.property.1,by
      intro j hj
      have ne : j≠i := fun h => by subst j; omega
      simp [oneCopy,Pi.single_eq_of_ne ne,w.property.2.1 j hj],by
      rw [← add_assoc,add_right_comm]
      exact w.property.2.2⟩

theorem split_tail (v : Counts n) (i : Fin n) : Function.Bijective (combine P v i) := by
  constructor
  · rintro (a|a) (b|b) e <;> have hh := congrArg Subtype.val e
    · exact congrArg Sum.inl (Subtype.ext hh)
    · have h := congrFun hh i
      change a.val i = (b.val+oneCopy i) i at h
      simp [oneCopy,a.property.2.1 i le_rfl] at h
    · have h := congrFun hh i
      change (a.val+oneCopy i) i = b.val i at h
      simp [oneCopy,b.property.2.1 i le_rfl] at h
    · change a.val+oneCopy i = b.val+oneCopy i at hh
      exact congrArg Sum.inr (Subtype.ext (add_right_cancel hh))
  · intro w
    by_cases h : w.val i=0
    · refine ⟨.inl ⟨w.val,w.property.1,?_,w.property.2.2⟩,rfl⟩
      intro j hj
      by_cases hi : j=i
      · exact hi ▸ h
      exact w.property.2.1 j (by have : j.val ≠ i.val := fun e => hi (Fin.ext e); omega)
    · let u := w.val-oneCopy i
      have eq : u+oneCopy i=w.val := by
        funext j
        by_cases hj : j=i
        · subst j; simp [u,oneCopy]; omega
        · simp [u,oneCopy,Pi.single_eq_of_ne hj]
      have hu : v+oneCopy i+u = v+w.val := by rw [add_right_comm,add_assoc,eq]
      have hz : ∀ j : Fin n, i.val+1≤j.val → u j = 0 := by
        intro j hj
        simp [u,w.property.2.1 j hj]
      exact ⟨.inr ⟨u,hu.symm ▸ w.property.1,hz,hu.symm ▸ w.property.2.2⟩,Subtype.ext eq⟩

theorem recursive (v : Counts n) (i : Fin n) :
    Nat.card (Tail P v (i.val+1)) =
      Nat.card (Tail P v i.val) + Nat.card (Tail P (v+oneCopy i) (i.val+1)) := by
  have hn : 0<n := lt_of_le_of_lt (Nat.zero_le _) i.isLt
  letI := finite_tail P hn v i.val
  letI := finite_tail P hn (v+oneCopy i) (i.val+1)
  rw [← Nat.card_sum]
  exact (Nat.card_congr (Equiv.ofBijective _ (split_tail P v i))).symm

theorem no_branch {v : Counts n} (hv : ZeroFree v) (i : Fin n) (hi : blocked v i.val) :
    Nat.card (Tail P (v+oneCopy i) (i.val+1))=0 := by
  haveI : IsEmpty (Tail P (v+oneCopy i) (i.val+1)) := by
    constructor
    intro w
    exact (zeroFree_insert hv i).mp
      (fun t ht hd => w.property.1 t (ht.trans le_self_add) hd) hi
  simp

end
end A002956.DeepExact

/-!
# Exact enumeration by forbidden subset sums

Each branch stores a bit mask, the maximum chosen label, the weight modulo
the group order, and an upper bound for the next label. The empty vector
contributes the singleton zero atom. Run this example after importing
`A002956.DeepExact`.

```lean
#eval (List.range 10).map (fun k => A002956.DeepExact.compute (k+1))
-- [1, 2, 4, 7, 15, 20, 48, 65, 119, 166]
```
-/

namespace A002956.DeepExact
open DeepPointed
variable {n : ℕ}

theorem length_insert (v : Counts n) (i : Fin n) :
    (∑ j, (v+oneCopy i) j) = (∑ j, v j)+1 := by
  simp [oneCopy,Pi.single_apply,Finset.sum_add_distrib]

/-- The length bound rules out fuel exhaustion. Every recursive call
either decreases the remaining index or increases the zero-free length. -/
theorem walk_correct (hn : 0<n) (k r : ℕ) (v : Counts n) (m B : ℕ)
    (hr : r≤n) (hv : ZeroFree v) (hm : Highest v m) (hb : Mask v B)
    (fuel : n+r≤k+∑ j, v j) :
    walk n k r m (weight v%n) B = Nat.card (Tail Largest v r) := by
  induction k generalizing r v m B with
  | zero =>
    have hl := length_lt hn hv
    omega
  | succ k ih =>
    cases r with
    | zero =>
      letI : NeZero n := ⟨hn.ne'⟩
      have h : m ≤ (n-weight v%n)%n ↔ Largest v := by
        rw [← ZMod.val_natCast n (weight v),← ZMod.neg_val']
        exact hm _
      rw [walk]
      split
      · next ht => exact (empty_yes Largest hv (h.mp ht)).symm
      · next ht => exact (empty_no Largest (mt h.mpr ht)).symm
    | succ r =>
      let i : Fin n := ⟨r,hr⟩
      have he : Nat.card (Tail Largest v (r+1)) =
          Nat.card (Tail Largest v r) + Nat.card (Tail Largest (v+oneCopy i) (r+1)) :=
        recursive Largest v i
      rw [walk,he,ih r v m B (by omega) hv hm hb (by omega)]
      congr 1
      split
      · next ht => exact (no_branch Largest hv i ((hb r).mp ht).2).symm
      · next ht =>
        have hv' : ZeroFree (v+oneCopy i) := (zeroFree_insert hv i).mpr
          (fun h => ht ((hb r).mpr ⟨hr,h⟩))
        have hu := ih (r+1) (v+oneCopy i) (max m i.val) (step n i.val B)
          hr hv' (highest_step hm i) (mask_step hb i) (by rw [length_insert]; omega)
        rw [weight_add,weight_oneCopy] at hu
        rw [Nat.mod_add_mod]
        exact hu

/-- The executable count includes the singleton zero atom and is valid
for every positive group order. -/
theorem correct (hn : 0<n) : compute n = a n := by
  have hv : ZeroFree (0 : Counts n) := fun w hw _ =>
    le_antisymm hw (fun _ => Nat.zero_le _)
  have hm : Highest (0 : Counts n) 0 := by intro t; simp
  have h := walk_correct hn (2*n) n 0 0 1 le_rfl hv hm (initial_mask hn) (by simp; omega)
  have e : Tail Largest (0 : Counts n) n = {v : Counts n // ZeroFree v ∧ Largest v} := by
    unfold Tail
    congr 1
    funext w
    simp [show ∀ i : Fin n, ¬(n ≤ i.val) from fun i => not_le.mpr i.isLt]
  rw [largest_count hn,← e]
  simpa only [compute,show weight (0 : Counts n) = 0 by simp [weight],Nat.zero_mod] using h

/-- Input convention for vectors with n nonzero-residue coordinates,
whose modulus is n+1. -/
def vectorCount (n : ℕ) := compute (n+1)-1

theorem vectorCount_eq (n : ℕ) : vectorCount n = a (n+1)-1 := by
  rw [vectorCount,correct (Nat.succ_pos _)]

end A002956.DeepExact
