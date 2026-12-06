import A002956.CoefficientTransfer
import A002956.CoefficientLedger

namespace A002956.Transfer
open ProfileRow Balance

/-- The color index d denotes residue -d, so adding an item of color c
looks up the old state at the index d+c. -/
def stepBool (g b j c : ℕ) (X : ℕ → ℕ → Bool) (m d : ℕ) : Bool :=
  X m d || (decide (m ≤ b) && (decide (j ≤ m) && X (m-j) ((d+c)%g)))

def initialBool (g : ℕ) (m c : ℕ) : Bool := decide (m = 0) && decide (c % g = 0)

def fullBool (g b : ℕ) (X : ℕ → ℕ → Bool) : Bool := (List.range g).all (X b)

theorem stepBool_correct {g : ℕ} (b j c : ℕ) {X : ℕ → ℕ → Bool} {Y : ℕ → ZMod g → Prop}
    (hx : ∀ m c : ℕ, X m c = true ↔ Y m (-(c : ZMod g))) :
    ∀ m d : ℕ, stepBool g b j c X m d = true ↔ addPair b j (c : ZMod g) Y m (-(d : ZMod g)) := by
  intro m d
  simp only [stepBool, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, hx,
    ZMod.natCast_mod, Nat.cast_add, addPair, sub_eq_add_neg, neg_add]

theorem initialBool_correct (g : ℕ) [NeZero g] :
    ∀ m c : ℕ, initialBool g m c = true ↔ (m=0 ∧ -(c : ZMod g)=0) := by
  intro m c
  simp only [initialBool, Bool.and_eq_true, decide_eq_true_eq, neg_eq_zero]
  rw [← ZMod.val_natCast, ZMod.val_eq_zero]

theorem fullBool_correct {g b : ℕ} [NeZero g] {X : ℕ → ℕ → Bool} {Y : ℕ → ZMod g → Prop}
    (hx : ∀ m c : ℕ, X m c = true ↔ Y m (-(c : ZMod g)))
    (h : fullBool g b X = true) : ∀ c, Y b c := by
  intro c
  have he := (List.all_eq_true.mp h) (-c).val (List.mem_range.mpr (ZMod.val_lt _))
  simpa only [ZMod.natCast_zmod_val, neg_neg] using (hx b _).mp he

theorem addPair_full {g b : ℕ} {Y : ℕ → ZMod g → Prop} (j : ℕ) (c : ZMod g)
    (h : ∀ d, Y b d) : ∀ d, addPair b j c Y b d :=
  fun d => Or.inl (h d)

theorem ledgerScore_full {g b : ℕ} {Y : ℕ → ZMod g → Prop} (hb : 0 < b)
    (h : ∀ c, Y b c) : ledgerScore g b Y = 0 := by
  haveI : IsEmpty {v : Ledger g b // Admissible Y v} := by
    constructor
    rintro ⟨v, he, hv⟩
    have hn : v ≠ 0 := by
      intro h0
      subst v
      simp [tagMass] at he
      omega
    apply hv v le_rfl hn
    rw [he]
    exact h _
  simp [ledgerScore]

end A002956.Transfer
