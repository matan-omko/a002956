import A002956.BandsDistribution

namespace A002956.SecondOrder
open Filter Topology
noncomputable section

theorem oscillation_mem (n : ℕ) :
    oscillation n ∈ ({0,(32/3:ℝ)^(1/4:ℝ),(32/3:ℝ)^(1/4:ℝ)/2} : Set ℝ) := by
  by_cases hn : n=0
  · simp [hn,oscillation]
  rw [oscillation_by_residue (Nat.pos_of_ne_zero hn)]
  split_ifs <;> simp

/-- The three limits exhaust the set of all subsequential limits. -/
theorem subsequential_limits (x : ℝ) :
    (∃ u : ℕ → ℕ, StrictMono u ∧ Tendsto (fun k => deviation (u k)) atTop (𝓝 x)) ↔
      x ∈ ({0,(32/3:ℝ)^(1/4:ℝ),(32/3:ℝ)^(1/4:ℝ)/2} : Set ℝ) := by
  constructor
  · rintro ⟨u,hu,ht⟩
    have ho := ht.sub (deviation_limit.comp hu.tendsto_atTop)
    simp only [Function.comp_apply,sub_sub_cancel,sub_zero] at ho
    have h : Set.Finite ({0,(32/3:ℝ)^(1/4:ℝ),(32/3:ℝ)^(1/4:ℝ)/2} : Set ℝ) := by simp
    exact h.isClosed.mem_of_tendsto ho (Eventually.of_forall (fun k => oscillation_mem (u k)))
  · simp only [Set.mem_insert_iff,Set.mem_singleton_iff]
    rintro (rfl | rfl | rfl)
    · exact ⟨fun k => 2*k+1,fun _ _ h => by dsimp; omega,limit_odd⟩
    · exact ⟨fun k => 4*k+2,fun _ _ h => by dsimp; omega,limit_four_mul_add_two⟩
    · exact ⟨fun k => 4*k,fun _ _ h => by dsimp; omega,limit_four_mul⟩

end
end A002956.SecondOrder
