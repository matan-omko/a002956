import Mathlib.Data.Nat.Totient
import Mathlib.Data.Fintype.Pi
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic

namespace A002956

/-- The multiplicity of each residue of the cyclic group of order n. -/
abbrev Counts (n : ℕ) := Fin n → ℕ

def weight {n : ℕ} (v : Counts n) : ℕ := ∑ i, i.val * v i

def IsAtom {n : ℕ} (v : Counts n) : Prop :=
  v ≠ 0 ∧ n ∣ weight v ∧
    ∀ w : Counts n, w ≤ v → w ≠ 0 → n ∣ weight w → w = v

noncomputable def a (n : ℕ) : ℕ := Nat.card {v : Counts n // IsAtom v}

theorem weight_add {n : ℕ} (u v : Counts n) : weight (u + v) = weight u + weight v := by
  simp [weight, Nat.mul_add, Finset.sum_add_distrib]

theorem weight_single {n : ℕ} (i : Fin n) (m : ℕ) :
    weight (Pi.single i m) = i.val * m := by
  classical
  simp [weight, Pi.single_apply, Finset.sum_ite_eq', mul_ite]

theorem atom_entry_le {n : ℕ} {v : Counts n} (hv : IsAtom v) (i : Fin n) : v i ≤ n := by
  by_contra! h
  have hn : n ≠ 0 := by have := i.isLt; omega
  let w : Counts n := Pi.single i n
  have hw : w ≤ v := by
    intro j
    by_cases hj : j = i
    · subst j; simpa [w] using h.le
    · simp [w, Pi.single_eq_of_ne hj]
  have hw0 : w ≠ 0 := by
    intro he
    have hh := congrFun he i
    simpa [w] using (show (Pi.single i n : Counts n) i ≠ (0 : Counts n) i by simpa using hn) hh
  have he := hv.2.2 w hw hw0 (by simp [w, weight_single])
  have hh := congrFun he i
  simp [w] at hh
  omega

noncomputable instance atomsFinite (n : ℕ) : Finite {v : Counts n // IsAtom v} := by
  let encode (v : {v : Counts n // IsAtom v}) (i : Fin n) : Fin (n+1) :=
    ⟨v.val i, Nat.lt_succ_of_le (atom_entry_le v.property i)⟩
  apply Finite.of_injective encode
  intro v w h
  exact Subtype.ext (funext fun i => congrArg Fin.val (congrFun h i))

/-- Multiplicities of parts 1 through m in g colors. A part occurs at most m times. -/
abbrev Colored (g m : ℕ) := Fin m × Fin g → Fin (m+1)

/-- Residue 0 indexes the largest part m; the remaining residues index themselves. -/
def partSize {m : ℕ} (i : Fin m) : ℕ := if i.val = 0 then m else i.val

def partWeight {g m : ℕ} (p : Colored g m) : ℕ :=
  ∑ i, partSize i.1 * (p i).val

noncomputable def partitions (g m : ℕ) : ℕ :=
  Nat.card {p : Colored g m // partWeight p = m}

theorem zero_residue_atom {n : ℕ} (hn : 0 < n) :
    IsAtom (Pi.single (⟨0,hn⟩ : Fin n) 1) := by
  let i : Fin n := ⟨0,hn⟩
  change IsAtom (Pi.single i 1)
  refine ⟨?_, by simp [weight_single, i], ?_⟩
  · intro hh
    simpa using congrFun hh i
  · intro w hw hw0 _
    have hz (j : Fin n) (hj : j ≠ i) : w j = 0 := by
      have h := hw j
      simpa [Pi.single_eq_of_ne hj] using h
    have hi : w i ≠ 0 := by
      intro h
      apply hw0
      funext j
      by_cases e : j = i
      · simpa [e] using h
      · exact hz j e
    funext j
    by_cases e : j = i
    · subst j
      have hh := hw i
      simp at hh ⊢
      omega
    · simp [Pi.single_eq_of_ne e, hz j e]

theorem a_pos {n : ℕ} (hn : 0 < n) : 0 < a n := by
  letI : Nonempty {v : Counts n // IsAtom v} :=
    ⟨⟨_, zero_residue_atom hn⟩⟩
  exact Nat.card_pos

end A002956
