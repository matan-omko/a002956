import Budget
import Mathlib.Algebra.IsPrimePow

/-! # The optimal schedule
The indices which increase the cost are exactly the primes and the even
positive powers of primes. The prime power at position b+1 is the first
row lost by an optimal design with b observations. -/

namespace Minimax

namespace Design
open Finset

/-- The sequence of indices where one more observation becomes necessary. -/
def Threshold (m : ℕ) : Prop := m.Prime ∨ ∃ p k : ℕ, p.Prime ∧ 0 < k ∧ m = p^(2*k)

noncomputable instance decidableThreshold : DecidablePred Threshold := Classical.decPred _

theorem Threshold.one_lt {m : ℕ} (hm : Threshold m) : 1 < m := by
  rcases hm with hp|⟨p,k,hp,hk,rfl⟩
  · exact hp.one_lt
  exact Nat.one_lt_pow (by omega) hp.one_lt

private def exponent (k : ℕ) := if k = 0 then 1 else 2*k

private theorem exp_pos (k : ℕ) : 0 < exponent k := by
  unfold exponent
  split <;> omega

private theorem exp_half (k : ℕ) : exponent k / 2 = k := by
  unfold exponent
  split <;> omega

/-- Count the schedule without overlap between different prime-power chains. -/
theorem cost_card (N : ℕ) : cost N = ((range (N+1)).filter Threshold).card := by
  rw [← card_slots]
  apply card_bij (fun z _ => z.1 ^ exponent z.2)
  · rintro ⟨p,k⟩ h
    obtain ⟨hp,hpN,hk⟩ := mem_slots.mp h
    change p ^ exponent k ∈ _
    rw [mem_filter, mem_range, Nat.lt_succ_iff]
    by_cases hz : k = 0
    · simpa [exponent,hz] using (show p ≤ N ∧ Threshold p from ⟨hpN,Or.inl hp⟩)
    rw [exponent,if_neg hz]
    exact ⟨hk, Or.inr ⟨p,k,hp,Nat.pos_of_ne_zero hz,rfl⟩⟩
  · rintro ⟨p,k⟩ h ⟨q,j⟩ h' he
    change p ^ exponent k = q ^ exponent j at he
    have he' : p ^ (exponent k - 1 + 1) = q ^ (exponent j - 1 + 1) := by
      rwa [Nat.sub_add_cancel (exp_pos k),Nat.sub_add_cancel (exp_pos j)]
    obtain ⟨rfl,hk⟩ := Nat.Prime.pow_inj (mem_slots.mp h).1 (mem_slots.mp h').1 he'
    have : k = j := by
      have h₁ := exp_pos k
      have h₂ := exp_pos j
      have h₃ := exp_half k
      have h₄ := exp_half j
      omega
    rw [this]
  · intro m hm
    rw [mem_filter,mem_range,Nat.lt_succ_iff] at hm
    rcases hm with ⟨hm,hp|⟨p,k,hp,hk,rfl⟩⟩
    · exact ⟨(m,0),mem_slots.mpr ⟨hp,hm,by simpa using hp.one_lt.le.trans hm⟩,
        by simp [exponent]⟩
    · have hpN := (Nat.le_self_pow (by omega : 2*k ≠ 0) p).trans hm
      exact ⟨(p,k),mem_slots.mpr ⟨hp,hpN,hm⟩,by simp [exponent,hk.ne']⟩

theorem cost_zero : cost 0 = 0 := by
  have h : ¬Threshold 0 := fun h => by have := h.one_lt; omega
  simp [cost_card,Finset.filter_singleton,h]

theorem cost_succ (N : ℕ) :
    cost (N+1) = cost N + if Threshold (N+1) then 1 else 0 := by
  rw [cost_card, cost_card, range_add_one (n:=N+1), filter_insert]
  split
  · rw [card_insert_of_not_mem (by simp)]
  · simp

theorem cost_mono : Monotone cost := by
  intro N M h
  rw [cost_card,cost_card]
  exact card_le_card (filter_subset_filter _ (range_mono (by omega)))

theorem cost_unbounded (b : ℕ) : ∃ m, b < cost m := by
  refine ⟨2^(2*(b+1)), ?_⟩
  rw [cost_card]
  have h : (range (b+1)).card ≤ ((range (2^(2*(b+1))+1)).filter Threshold).card := by
    apply card_le_card_of_injOn (fun k : ℕ => 2^(2*(k+1)))
    · intro k hk
      rw [mem_range] at hk
      rw [mem_filter,mem_range,Nat.lt_succ_iff]
      exact ⟨Nat.pow_le_pow_right (by decide : 0 < 2) (by omega),
        Or.inr ⟨2,k+1,Nat.prime_two,Nat.succ_pos _,rfl⟩⟩
    · intro i _ j _ hij
      have := Nat.pow_right_injective (by decide : 2 ≤ 2) hij
      omega
  rwa [card_range] at h

theorem exists_crossing (b : ℕ) : ∃ m, 0 < m ∧ cost (m-1) ≤ b ∧ b < cost m := by
  -- Choose the first index at which the budget is exceeded.
  have hs := Nat.isLeast_find (cost_unbounded b)
  let j := Nat.find (cost_unbounded b)
  have hj : b < cost j := hs.1
  have hj' : 0 < j := Nat.pos_of_ne_zero (fun he => by rw [he,cost_zero] at hj; omega)
  exact ⟨j,hj', le_of_not_gt (fun h' => (show ¬j ≤ j-1 by omega) (hs.2 h')),hj⟩

theorem crossing_iff {m b : ℕ} :
    (0 < m ∧ cost (m-1) ≤ b ∧ b < cost m) ↔ Threshold m ∧ cost (m-1) = b := by
  obtain _|n := m
  · have h : ¬Threshold 0 := fun h => by have := h.one_lt; omega
    simp [h]
  rw [cost_succ,Nat.add_sub_cancel]
  split <;> rename_i h <;> simp [h]
  omega

theorem crossing_unique {m n b : ℕ}
    (hm : 0 < m ∧ cost (m-1) ≤ b ∧ b < cost m)
    (hn : 0 < n ∧ cost (n-1) ≤ b ∧ b < cost n) : m = n := by
  apply le_antisymm
  · by_contra! h
    exact (not_le.mpr hn.2.2) ((cost_mono (show n ≤ m-1 by omega)).trans hm.2.1)
  · by_contra! h
    exact (not_le.mpr hm.2.2) ((cost_mono (show m ≤ n-1 by omega)).trans hn.2.1)

theorem threshold_at (b : ℕ) :
    ∃! m, Threshold m ∧ ((range m).filter Threshold).card = b := by
  have hi (m : ℕ) :
      (Threshold m ∧ ((range m).filter Threshold).card = b) ↔
      (0 < m ∧ cost (m-1) ≤ b ∧ b < cost m) := by
    rw [crossing_iff,cost_card]
    exact and_congr_right fun hm => by rw [Nat.sub_add_cancel hm.one_lt.le]
  obtain ⟨m,h⟩ := exists_crossing b
  exact ⟨m,(hi m).mpr h,fun n hn => crossing_unique ((hi n).mp hn) h⟩

end Design
end Minimax
