import TailTransfer
import Fibers
import DesignTail
import Triangular

/-! # Exact tail optimality for divisor observations

A separated expansion only needs the information partition of its
lower block to agree with that of the prefix. No triangular form,
smooth dependence, or nonvanishing of individual rows is required. -/

namespace Minimax
open AsymptoticMinimax FiberMinimax Filter
noncomputable section

variable {D : Dictionary} {p c : ℕ → ℕ → ℝ} {f : ℕ → ℝ}
  {s N b : ℕ} {r : ℝ} {S : Finset ℕ}

/-- Feasible tolerances at a given observation budget. -/
def tailBudget (D : Dictionary) (p : ℕ → ℕ → ℝ) (s : ℕ) (f : ℕ → ℝ) (N b : ℕ) : Set ℝ :=
  {r | ∃ S : Finset ℕ, 0 ∉ S ∧ S.card ≤ b ∧
    PolynomialBound (D.observe S) p s f (Set.Ici N) r}

namespace SameInfo

variable (h : SameInfo D c s)
    (hp : Scale atTop p s) (hf : Fits atTop p s f c)
    (hc : ∃ q : ℕ, 0 < q ∧ Function.Periodic (c s) q)
    (hn : ∀ n ≥ N, p s n ≠ 0)
include h hp hf hc hn

theorem reduction (h0 : 0 ∉ S) :
    PolynomialBound (D.observe S) p s f (Set.Ici N) r ↔
    Design.Covers s S ∧ Joint.Fits (D.observe S) (topResidual p c s f) N r := by
  have hper : ∀ i ≤ s, ∃ q : ℕ, 0 < q ∧ Function.Periodic (c i) q := by
    intro i hi
    rcases hi.eq_or_lt with rfl | hi
    · exact hc
    · exact h.periodic i hi
  have hr := recurrent_of_periodic hper (D.observe_periodic S.finite_toSet h0)
  rw [polynomialBound_iff hp hf hr (Ici_mem_atTop N) hn, h.recovers S.finite_toSet]
  rfl

theorem exact_design :
    IsLeast (tailBudget D p s f N (Design.cost s))
      (Joint.radius (D.observe (Design.design s)) (topResidual p c s f) N) := by
  obtain ⟨q,hq,hcq⟩ := hc
  obtain ⟨B,hB⟩ := bounded_by_periodic hq hcq (topResidual_limit hp hf)
  have hm := Joint.minimax (W := D.observe (Design.design s)) (X := N)
    (z := topResidual p c s f) (B := B) (fun n _ => hB n)
  have hc' : ∃ q : ℕ, 0 < q ∧ Function.Periodic (c s) q := ⟨q,hq,hcq⟩
  refine ⟨⟨_,Design.design_pos s,(Design.card_design s).le,
    (h.reduction hp hf hc' hn (Design.design_pos s)).mpr ⟨Design.design_covers s,hm.1⟩⟩,?_⟩
  rintro r ⟨S,h0,hcard,ht⟩
  obtain ⟨hS,g,hg⟩ := (h.reduction hp hf hc' hn h0).mp ht
  obtain ⟨φ,hφ⟩ := Design.simulates D hS hcard
  refine hm.2 ⟨g ∘ φ,fun n hN => ?_⟩
  simpa only [Function.comp_apply,hφ] using hg n hN

/-- The minimal budget for *any* finite bound is independent of N. -/
theorem finite_budget_iff :
    (tailBudget D p s f N b).Nonempty ↔ Design.cost s ≤ b := by
  constructor
  · rintro ⟨r,S,h0,hb,ht⟩
    exact (Design.cost_le ((h.reduction hp hf hc hn h0).mp ht).1).trans hb
  · intro hb
    obtain ⟨T,h0,ht,he⟩ := (h.exact_design hp hf hc hn).1
    exact ⟨_,T,h0,ht.trans hb,he⟩

end SameInfo
end
end Minimax
