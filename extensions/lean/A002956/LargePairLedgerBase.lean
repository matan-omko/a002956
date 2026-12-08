import A002956.CoefficientLedger

namespace A002956.ProfileRow
open Balance Finset
variable {g b : ℕ}

namespace LedgerEval
abbrev Bits := ℕ → ℕ → Bool

def push (w c : ℕ) (X : Bits) : Bits :=
  fun m y => X m y || X (m+w) (y+c)

def copies (w c : ℕ) (next : ℕ → Bits → ℕ) : ℕ → ℕ → Bits → ℕ
  | 0,m,X => next m X
  | k+1,m,X => next m X + if m < w ∨ X w c = true then 0
      else copies w c next k (m-w) (push w c X)

def sweep : List (Slot g b) → ℕ → Bits → ℕ
  | [] => fun m _ => if m=0 then 1 else 0
  | i::L => copies i.1.val (i.2.val + (if i.1.val=0 then 0 else 1)) (sweep L) (g+b)

def slots (g b : ℕ) : List (Slot g b) := List.finRange (b+1) ×ˢ List.finRange g

noncomputable section
abbrev Vec (g b : ℕ) := Slot g b → ℕ
def wt (i : Slot g b) := i.1.val
def col (i : Slot g b) : ZMod g := slotColor i
def mass (v : Vec g b) := Packets.mass wt v
def tint (v : Vec g b) := Transfer.color col v
def safe (Y : ℕ → ZMod g → Prop) (v : Vec g b) :=
  ∀ u≤v, u≠0 → ¬ Y (mass u) (-tint u)
def bad (Y : ℕ → ZMod g → Prop) (v : Vec g b) (m c : ℕ) :=
  ∃ u≤v, Y (m+mass u) (-((c:ZMod g)+tint u))
abbrev Tail (Y : ℕ → ZMod g → Prop) (v : Vec g b) (L : List (Slot g b)) :=
  {w : Vec g b // safe Y (v+w) ∧ mass (v+w)=b ∧ (∀ i, (v+w) i≤g+b) ∧
    ∀ i, i∉L → w i=0}

variable {Y : ℕ → ZMod g → Prop} {v : Vec g b}
theorem mass_add (i : Slot g b) : mass (v + Pi.single i 1) = mass v + wt i :=
  Differences.mass_add _ _ _

theorem tint_add (i : Slot g b) : tint (v + Pi.single i 1) = tint v + col i :=
  Transfer.color_add _ _ _

theorem decomp {u : Vec g b} {i : Slot g b}
    (h : u≤v+Pi.single i 1) (h' : ¬u≤v) :
    ∃ z≤v, u=z+Pi.single i 1 := by
  have hi : ¬u i≤v i := by
    intro ha
    apply h'
    intro j
    by_cases he : j=i
    · subst j; exact ha
    · simpa [Pi.single_eq_of_ne he] using h j
  let z := u-Pi.single i (1:ℕ)
  have e : z+Pi.single i 1=u := by
    funext j
    by_cases hj : j=i
    · subst j; simp [z]; omega
    · simp [z,Pi.single_eq_of_ne hj]
  exact ⟨z,le_of_add_le_add_right (e.le.trans h),e.symm⟩

theorem bad_add (i : Slot g b) (m c : ℕ) :
    bad Y (v + Pi.single i 1) m c ↔
      bad Y v m c ∨ bad Y v (m+wt i) (c+slotColor i) := by
  constructor
  · rintro ⟨u,hu,he⟩
    by_cases h : u≤v
    · exact .inl ⟨u,h,he⟩
    obtain ⟨z,hz,rfl⟩ := decomp hu h
    right; refine ⟨z,hz,?_⟩
    rw [mass_add,tint_add] at he
    rw [Nat.cast_add,add_right_comm m,add_assoc,add_right_comm (c:ZMod g),add_assoc]
    exact he
  · rintro (⟨u,h,he⟩|⟨u,h,he⟩)
    · exact ⟨u,h.trans le_self_add,he⟩
    · refine ⟨u+Pi.single i 1,add_le_add_right h _,?_⟩
      rw [mass_add,tint_add,← add_assoc,add_right_comm m,← add_assoc,add_right_comm (c:ZMod g)]
      rw [Nat.cast_add] at he
      exact he

theorem safe_add (h : safe Y v) (i : Slot g b) :
    safe Y (v + Pi.single i 1) ↔ ¬ bad Y v (wt i) (slotColor i) := by
  constructor
  · rintro h' ⟨u,hu,he⟩
    apply h' (u+Pi.single i 1) (add_le_add_right hu _) (by
      intro e; have := congrFun e i; simp at this)
    rw [mass_add,tint_add,add_comm,add_comm (tint u)]
    exact he
  · intro ha u hu hn he
    by_cases hu0 : u≤v
    · exact h u hu0 hn he
    obtain ⟨z,hz,rfl⟩ := decomp hu hu0
    apply ha; refine ⟨z,hz,?_⟩
    rw [mass_add,tint_add,add_comm,add_comm (tint z)] at he
    exact he

instance finite_tail (Y : ℕ → ZMod g → Prop) (v : Vec g b) (L : List (Slot g b)) :
    Finite (Tail Y v L) := by
  let enc (w : Tail Y v L) (i : Slot g b) : Fin (g+b+1) :=
    ⟨w.val i,Nat.lt_succ_of_le ((Nat.le_add_left _ _).trans (w.property.2.2.1 i))⟩
  exact Finite.of_injective enc (fun _ _ e =>
    Subtype.ext (funext fun i => congrArg Fin.val (congrFun e i)))

end
end LedgerEval

def ledgerCompute (g b : ℕ) (X : ℕ → ℕ → Bool) : ℕ :=
  LedgerEval.sweep (LedgerEval.slots g b) b X

end A002956.ProfileRow
