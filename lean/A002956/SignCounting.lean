import A002956.SignTotient
import Mathlib.NumberTheory.PrimeCounting

/-! # Counting the moduli on the positive side of the inequality

Only the finitely many possible failures of the classification contribute to
the signed constant. The cutoff for the square term is the integer square root.
-/

namespace A002956.Sign
open Filter Finset

/-- Count positive integers up to and including `N` with property `P`. -/
noncomputable def countUpTo (P : ℕ → Prop) (N : ℕ) : ℕ := by
  classical
  exact ((Icc 1 N).filter P).card

private theorem count_succ (P : ℕ → Prop) [DecidablePred P] (N : ℕ) :
    countUpTo P (N+1) = countUpTo P N + if P (N+1) then 1 else 0 := by
  classical
  unfold countUpTo
  rw [← Nat.Icc_insert_succ_right (show 1 ≤ N + 1 by omega), filter_insert]
  by_cases h : P (N+1) <;> simp [h]

/-- The two sets in the classification are disjoint. -/
theorem count_prime_or_square (N : ℕ) :
    countUpTo (fun n => n.Prime ∨ primeSquare n) N =
      Nat.primeCounting N + Nat.primeCounting (Nat.sqrt N) := by
  classical
  let S := fun m : ℕ => (range (m+1)).filter Nat.Prime
  have hS (m p : ℕ) : p ∈ S m ↔ p ≤ m ∧ p.Prime := by
    simp [S, Nat.lt_succ_iff]
  have cardS (m : ℕ) : (S m).card = Nat.primeCounting m :=
    (Nat.count_eq_card_filter_range Nat.Prime (m+1)).symm
  unfold countUpTo
  refine Eq.trans (b := (S N ∪ (S N.sqrt).image (fun p => p ^ 2)).card) ?_ ?_
  · apply congrArg Finset.card
    ext n
    simp only [mem_filter, mem_Icc, mem_union, mem_image, hS, Nat.le_sqrt']
    constructor
    · rintro ⟨⟨_, hn⟩, hp | ⟨p, hp, rfl⟩⟩
      · exact Or.inl ⟨hn, hp⟩
      · exact Or.inr ⟨p, ⟨hn, hp⟩, rfl⟩
    · rintro (⟨hn, hp⟩ | ⟨p, ⟨hn, hp⟩, rfl⟩)
      · exact ⟨⟨hp.pos, hn⟩, Or.inl hp⟩
      · exact ⟨⟨pow_pos hp.pos _, hn⟩, Or.inr ⟨p, hp, rfl⟩⟩
  have hd : Disjoint (S N) ((S N.sqrt).image (fun p => p ^ 2)) := by
    rw [disjoint_left]
    intro n hn h
    obtain ⟨p, _, rfl⟩ := mem_image.mp h
    exact Nat.Prime.not_prime_pow (le_refl 2) ((hS _ _).mp hn).2
  have hi : Function.Injective (fun p : ℕ => p ^ 2) := by
    intro p q h
    simpa only [Nat.sqrt_eq'] using congrArg Nat.sqrt h
  rw [card_union_of_disjoint hd, card_image_of_injective _ hi, cardS, cardS]

/-- The number of exceptions below a moving cutoff contributes a fixed integer
once the cutoff has passed the last exception. -/
theorem count_eventually {P : ℕ → Prop}
    (h : ∀ᶠ n in atTop, P n ↔ n.Prime ∨ primeSquare n) :
    ∃ c : ℤ, ∀ᶠ n in atTop, (countUpTo P n : ℤ) =
      (Nat.primeCounting n : ℤ) + Nat.primeCounting (Nat.sqrt n) + c := by
  classical
  obtain ⟨m, hm⟩ := eventually_atTop.1 h
  let Q : ℕ → Prop := fun n => n.Prime ∨ primeSquare n
  refine ⟨(countUpTo P m : ℤ) - countUpTo Q m, eventually_atTop.2 ⟨m, ?_⟩⟩
  intro n hn
  rw [← Int.natCast_add, ← count_prime_or_square]
  change (countUpTo P n : ℤ) = (countUpTo Q n : ℤ) + _
  induction n, hn using Nat.le_induction with
  | base => omega
  | succ n hn ih =>
    have he : P (n+1) ↔ Q (n+1) := hm _ (by omega)
    rw [count_succ P, count_succ Q, if_congr he rfl rfl]
    omega

end A002956.Sign
