import Budget

/-! # Rigidity of the optimal nested design

Optimality at a single prefix can leave a choice of exponent. At the odd
endpoint of each slot its odd query is forced. Nesting transports this
choice back to the first prefix where the slot occurs. -/

namespace Minimax.Design
open Finset

variable {N p e k : ℕ} {A : Finset ℕ}

/-- Every query of an optimal design was selected by a slot. -/
theorem pick_image (h : Covers N A) (hc : A.card = cost N) :
    (slots N).image (pick A) = A := by
  apply eq_of_subset_of_card_le (image_subset_iff.mpr fun _ hz => pick_maps h hz)
  rw [card_image_iff.mpr (pick_inj N A), card_slots, hc]

/-- An optimal design containing a prime power has its slot, and this is the
unique query of the design in that slot. -/
theorem query_slot (h : Covers N A) (hc : A.card = cost N)
    (hp : p.Prime) (hm : p^(e+1) ∈ A) :
    (p,(e+1)/2) ∈ slots N ∧ pick A (p,(e+1)/2) = p^(e+1) := by
  rw [← pick_image h hc] at hm
  obtain ⟨⟨q,j⟩,hj,he⟩ := mem_image.mp hm
  obtain ⟨d,hd,hj'⟩ := pick_exp A q j
  obtain ⟨rfl,rfl⟩ := Nat.Prime.pow_inj (mem_slots.mp hj).1 hp (hd.symm.trans he)
  rw [hj']
  exact ⟨hj,he⟩

/-- Each odd power is forced at its own prefix. The next even power
would require a slot which has not yet entered the budget. -/
theorem odd_forced (hp : p.Prime) (h : Covers (p^(2*k+1)) A)
    (hc : A.card = cost (p^(2*k+1))) : pick A (p,k) = p^(2*k+1) := by
  rcases h p (2*k+1) hp (by omega) le_rfl with he|he
  · simpa only [show (2*k+1)/2 = k by omega] using (query_slot h hc hp he).2
  · have hn := (mem_slots.mp (query_slot h hc hp he.2.2).1).2.2
    exact False.elim (not_le_of_gt (Nat.pow_lt_pow_right hp.one_lt (by omega : 2*k+1 <
      2*((2*k+1+1)/2))) hn)

/-- The odd-power design is the unique nested family optimal at every prefix. -/
theorem nested_unique {S : ℕ → Finset ℕ} (hm : Monotone S)
    (h : ∀ n, Covers n (S n)) (hc : ∀ n, (S n).card = cost n) : S = design := by
  funext n
  symm
  refine eq_of_subset_of_card_le ?_ (by rw [card_design, hc])
  intro x hx
  obtain ⟨⟨p,k⟩,hz,rfl⟩ := mem_image.mp hx
  obtain ⟨hp,hpn,hkn⟩ := mem_slots.mp hz
  let t := p^(2*k+1)
  let m := min n t
  have hs : (p,k) ∈ slots m := mem_slots.mpr
    ⟨hp, le_min hpn (Nat.le_self_pow (by omega) p),
      le_min hkn (Nat.pow_le_pow_right hp.pos (by omega))⟩
  have hy : pick (S m) (p,k) ∈ S m := pick_maps (h m) hs
  obtain ⟨d,hd,he⟩ := pick_exp (S m) p k
  rw [hd] at hy
  have hh := (query_slot (h t) (hc t) hp (hm (min_le_right n t) hy)).2
  rw [he, odd_forced hp (h t) (hc t)] at hh
  change p^(2*k+1) ∈ S n
  rw [hh]
  exact hm (min_le_left n t) hy

end Minimax.Design
