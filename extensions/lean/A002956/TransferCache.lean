import A002956.TransferBits
namespace A002956.Transfer

/-- A finite lookup certificate. No ordering or uniqueness of keys is trusted. -/
inductive Cache where
  | empty
  | node (key : ℕ) (value : List ℤ) (left right : Cache)

namespace Cache

def find : Cache → ℕ → Option (List ℤ)
  | .empty, _ => none
  | .node k v l r, x => if x = k then some v else if x < k then l.find x else r.find x

def check : Cache → (ℕ → List ℤ → Bool) → Bool
  | .empty, _ => true
  | .node k v l r, p => p k v && l.check p && r.check p

def Valid (T : Cache) (f : ℕ → List ℤ) : Prop := ∀ x v, T.find x = some v → f x = v

theorem get_checked {p : ℕ → List ℤ → Bool} {T : Cache} (h : T.check p = true)
    {x : ℕ} {v : List ℤ} (e : T.find x = some v) : p x v = true := by
  induction T with
  | empty => simp [find] at e
  | node k w l r il ir =>
    simp only [check,Bool.and_eq_true] at h
    rw [find] at e
    split at e
    · next eq => cases e; exact eq.symm ▸ h.1.1
    · split at e
      · exact il h.1.2 e
      · exact ir h.2 e

theorem check_node {p : ℕ → List ℤ → Bool} {k : ℕ} {w : List ℤ} {l r : Cache}
    (hw : p k w = true) (hl : l.check p = true) (hr : r.check p = true) :
    (node k w l r).check p = true := by simp only [check,hw,hl,hr,Bool.and_self]

def guardBase (score : ℕ → ℕ) (x : ℕ) (v : List ℤ) := decide ([(score x:ℤ)] = v)

def successor (g b j c x a : ℕ) := (stepBits g b j c)^[a] x

def guardStep (g b j c : ℕ) (U : Cache) (x : ℕ) (v : List ℤ) : Bool :=
  if 0<b ∧ fullBool g b (readBits g x) = true then decide (v = []) else
  let out := fun a => U.find (successor g b j c x a)
  (List.range (b/j+1)).all (fun a => (out a).isSome) &&
    decide ((chain j (fun a => (out a).getD []) (b/j)).1 = v)

theorem base_ok (g b : ℕ) (score : ℕ → ℕ) {T : Cache}
    (ok : T.check (guardBase score) = true) : T.Valid (runBits g b score []) := by
  intro x v hv
  rw [runBits]
  exact of_decide_eq_true (get_checked ok hv)

theorem chain_congr (j : ℕ) {p q : ℕ → List ℤ} (a : ℕ)
    (he : ∀ k ≤ a, p k = q k) : chain j p a = chain j q a := by
  induction a with
  | zero => rw [chain,chain,he _ le_rfl]
  | succ k ih =>
    rw [chain,chain,he _ le_rfl,ih (fun m h => he m (by omega))]

theorem step_ok {g b : ℕ} {score : ℕ → ℕ} {i : Fin b × Fin g} {L : List (Fin b × Fin g)}
    {T U : Cache} (h : U.Valid (runBits g b score L))
    (ok : T.check (guardStep g b (i.1.val+1) i.2.val U) = true) :
    T.Valid (runBits g b score (i::L)) := by
  intro x v hv
  have hh := get_checked ok hv
  rw [runBits]
  unfold guardStep at hh
  split
  · next e => rw [if_pos e] at hh; exact (of_decide_eq_true hh).symm
  · next e =>
    rw [if_neg e] at hh
    dsimp only at hh
    rw [Bool.and_eq_true] at hh
    obtain ⟨hs,he⟩ := hh
    apply Eq.trans _ (of_decide_eq_true he)
    apply congrArg Prod.fst
    apply chain_congr
    intro k hk
    have hm := List.all_eq_true.mp hs k (List.mem_range.mpr (Nat.lt_succ_of_le hk))
    dsimp only [successor] at hm ⊢
    rw [show ∀ z : ℕ, forceNat (runBits g b score L) z = runBits g b score L z from fun z => by cases z <;> rfl]
    cases heq : U.find ((stepBits g b (i.1.val+1) i.2.val)^[k] x) with
    | none => simp [heq] at hm
    | some w => exact h _ _ heq

end Cache
end A002956.Transfer
