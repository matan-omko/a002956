import ArithmeticInfo
import Schedule

/-! # The odd-power design dominates every minimum design

A tight cover contains one query from each slot. An even pick is
already a target of the prefix, and an odd pick is itself canonical.
Thus *all* the information in any competing tight cover can be recovered,
even for targets that depend on more than the next profile. -/

namespace Minimax.Design
open Finset

variable (D : Dictionary) {N : ℕ} {S : Finset ℕ}

/-- The canonical query partition refines that of every tight cover. -/
theorem refines (hS : Covers N S) (hc : S.card ≤ cost N) {i j : ℕ}
    (he : D.observe (design N) i = D.observe (design N) j) :
    D.observe S i = D.observe S j := by
  have hs := surjOn_of_injOn_of_card_le (pick S) (pick_maps hS)
    (pick_inj N S) (hc.trans_eq (card_slots N).symm)
  refine D.observe_eq_iff.mpr fun d hd => ?_
  obtain ⟨⟨p,k⟩, hk, rfl⟩ := hs hd
  obtain ⟨hp,_,hle⟩ := mem_slots.mp hk
  simp only [pick]
  split
  · rename_i h
    have hk' : 0 < 2*k := by have := h.1; omega
    exact D.info_seen hp hk' (design_covers N p (2*k) hp hk' hle) he
  · exact D.observe_eq_iff.mp he _ (mem_image.mpr ⟨(p,k),hk,rfl⟩)

/-- A decoder exists for the entire vector of a rival design. -/
theorem simulates (hS : Covers N S) (hc : S.card ≤ cost N) :
    ∃ φ : (↥(design N) → ℝ) → (↥S → ℝ), ∀ n, φ (D.observe (design N) n) = D.observe S n := by
  have h : Function.FactorsThrough (D.observe S) (D.observe (design N)) :=
    fun _ _ he => refines D hS hc he
  exact ⟨_, h.extend_apply (fun _ => D.observe S 0)⟩

/-- The decision space, set of inputs of interest and loss are arbitrary. -/
theorem universal {Y : Type*} (ok : ℕ → Y → Prop) :
    (∃ T : Finset ℕ, Covers N T ∧ T.card ≤ cost N ∧
      ∃ f : (↥T → ℝ) → Y, ∀ n, ok n (f (D.observe T n))) ↔
    ∃ f : (↥(design N) → ℝ) → Y, ∀ n, ok n (f (D.observe (design N) n)) := by
  constructor
  · rintro ⟨T,ht,hc,f,hf⟩
    obtain ⟨φ,hφ⟩ := simulates D ht hc
    exact ⟨f ∘ φ, fun n => by simpa only [Function.comp_apply,hφ] using hf n⟩
  · rintro ⟨f,h⟩
    exact ⟨design N,design_covers N,(card_design N).le,f,h⟩

end Minimax.Design
