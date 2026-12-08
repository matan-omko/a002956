import Dictionary
import Mathlib.Data.Nat.Prime.Int
import Mathlib.Data.Nat.Log
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Union

/-! # Optimal nonadaptive budgets for triangular divisor expansions

A slot (p,k) costs one observation. At k=0 it is forced by the prime p.
For k>0 the row at exponent 2k requires at least one of exponents 2k and 2k+1.
The odd choice in every slot is simultaneously optimal for every prefix. -/

namespace Minimax.Design
open Finset

def primes (N : ℕ) := (range (N+1)).filter Nat.Prime

def slots (N : ℕ) : Finset (ℕ × ℕ) :=
  (primes N).biUnion (fun p => (range (Nat.log p N / 2 + 1)).image (Prod.mk p))

def cost (N : ℕ) := ∑ p ∈ primes N, (Nat.log p N / 2 + 1)

def Covers (N : ℕ) (S : Set ℕ) : Prop :=
  ∀ p e : ℕ, p.Prime → 0 < e → p^e ≤ N → Seen S p e

def ask (z : ℕ × ℕ) := z.1 ^ (2*z.2+1)
def design (N : ℕ) : Finset ℕ := (slots N).image ask

variable {N p k : ℕ}

theorem mem_slots : (p,k) ∈ slots N ↔ p.Prime ∧ p ≤ N ∧ p^(2*k) ≤ N := by
  simp only [slots, primes, mem_biUnion, mem_image, mem_filter, mem_range, Prod.mk.injEq]
  constructor
  · rintro ⟨q, ⟨hq,h⟩, i, hi, rfl, rfl⟩
    exact ⟨h, by omega, (Nat.pow_le_iff_le_log h.one_lt (by have := h.pos; omega)).mpr (by omega)⟩
  · rintro ⟨h,hp,hk⟩
    have := Nat.le_log_of_pow_le h.one_lt hk
    exact ⟨p, ⟨by omega,h⟩, k, by omega, rfl, rfl⟩

theorem card_slots (N : ℕ) : (slots N).card = cost N := by
  unfold slots cost
  rw [card_biUnion]
  · apply sum_congr rfl
    intro p _
    rw [card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2), card_range]
  · intro p _ q _ h
    apply disjoint_left.mpr
    intro t ht hu
    obtain ⟨i, _, rfl⟩ := mem_image.mp ht
    obtain ⟨j, _, he⟩ := mem_image.mp hu
    exact h (Prod.mk.inj he).1.symm

theorem design_mono : Monotone design := by
  intro N M h
  apply image_mono
  rintro ⟨p,k⟩ hk
  obtain ⟨hp,hpN,hkN⟩ := mem_slots.mp hk
  exact mem_slots.mpr ⟨hp,hpN.trans h,hkN.trans h⟩

theorem design_pos (N : ℕ) : 0 ∉ design N := by
  intro h
  obtain ⟨⟨p,k⟩,hk,he⟩ := mem_image.mp h
  exact (pow_ne_zero _ (mem_slots.mp hk).1.ne_zero) he

private theorem ask_mem (h : p.Prime) (hp : p ≤ N) (hk : p^(2*k) ≤ N) :
    p^(2*k+1) ∈ design N :=
  mem_image.mpr ⟨(p,k),mem_slots.mpr ⟨h,hp,hk⟩,rfl⟩

theorem design_covers (N : ℕ) : Covers N (design N : Set ℕ) := by
  intro p e h he hn
  have hp := (Nat.le_self_pow he.ne' p).trans hn
  have aux : ∀ k, 2*k ≤ e → p^(2*k+1) ∈ design N :=
    fun k hk => ask_mem h hp ((Nat.pow_le_pow_right h.pos hk).trans hn)
  by_cases ho : e = 2*(e/2)+1
  · left
    exact (congrArg (fun j => p^j ∈ design N) ho).mpr (aux (e/2) (by omega))
  right
  refine ⟨by omega, ?_, ?_⟩
  · rw [show e-1 = 2*(e/2-1)+1 by omega]
    exact aux (e/2-1) (by omega)
  · rw [show e+1 = 2*(e/2)+1 by omega]
    exact aux (e/2) (by omega)

def pick (S : Finset ℕ) (z : ℕ × ℕ) :=
  if 0 < z.2 ∧ z.1^(2*z.2) ∈ S then z.1^(2*z.2) else ask z

theorem pick_exp (S : Finset ℕ) (p k : ℕ) :
    ∃ e, pick S (p,k) = p^(e+1) ∧ (e+1)/2 = k := by
  simp only [pick, ask]
  split
  · rename_i h
    exact ⟨2*k-1, by rw [show 2*k-1+1 = 2*k by omega], by omega⟩
  · exact ⟨2*k, rfl, by omega⟩

theorem pick_maps {S : Finset ℕ} (h : Covers N S) :
    Set.MapsTo (pick S) (slots N) S := by
  rintro ⟨p,k⟩ hk
  obtain ⟨hp,hN,hkN⟩ := mem_slots.mp hk
  simp only [pick, ask]
  split
  · exact (by assumption : 0 < k ∧ p^(2*k) ∈ S).2
  · rename_i hn
    by_cases hz : k = 0
    · subst k
      simpa [Seen] using h p 1 hp one_pos (by simpa)
    rcases h p (2*k) hp (by omega) hkN with h₁|h₂
    · exact (hn ⟨by omega,h₁⟩).elim
    · exact h₂.2.2

theorem pick_inj (N : ℕ) (S : Finset ℕ) : Set.InjOn (pick S) (slots N) := by
  rintro ⟨p,k⟩ hk ⟨q,j⟩ hj he
  obtain ⟨e,h₁,h₂⟩ := pick_exp S p k
  obtain ⟨d,h₃,h₄⟩ := pick_exp S q j
  obtain ⟨rfl,rfl⟩ := Nat.Prime.pow_inj (mem_slots.mp hk).1 (mem_slots.mp hj).1
    (h₁.symm.trans (he.trans h₃))
  rw [← h₂, ← h₄]

theorem cost_le {S : Finset ℕ} (h : Covers N S) : cost N ≤ S.card := by
  rw [← card_slots]
  exact card_le_card_of_injOn (pick S) (pick_maps h) (pick_inj N S)

theorem card_design (N : ℕ) : (design N).card = cost N :=
  le_antisymm (card_image_le.trans (card_slots N).le) (cost_le (design_covers N))

theorem optimal (N : ℕ) :
    IsLeast {b | ∃ S : Finset ℕ, Covers N S ∧ S.card = b} (cost N) := by
  refine ⟨⟨design N, design_covers N, card_design N⟩, ?_⟩
  rintro _ ⟨S, h, rfl⟩
  exact cost_le h

end Minimax.Design
