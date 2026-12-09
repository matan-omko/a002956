import UnifiedResult
import ShiftInvariant
import ScalarPair

/-! # The actual optimum and a limitation of reducing it to two scalars

See uniform_recovery for the count and short_formula for the coefficient
version. A single perturbation below leaves all the fixed coefficient
diameters unchanged. The perturbed optimum exceeds even the original
finite-tail optimum by a factor of at least 2^s on the indicated tails.
-/
namespace A002956.Joint
noncomputable section
open Filter Real Minimax Minimax.A002956Result PolarEnvelope

theorem obstruction_for_reference :
    ∃ u : ℝ, 0 < u ∧ ∀ δ : ℝ, 0 < δ → δ ≤ u →
      ∃ t : ℝ, 1 ≤ t ∧ ∀ᶠ b : ℕ in atTop,
        let s := degree b
        let N := 16^s
        let W := observe (Design.design s)
        let r := _root_.Joint.radius W (fun n => Z s n + ScalarObstruction.R t s n) N
        IsLeast (tailBudget Arithmetic.dict scales s
          (ScalarObstruction.target t Power.normalized) N b) r ∧
        _root_.Joint.radius W (ScalarObstruction.shifted t coeff s) N = sharp (s+1) ∧
        max (E s N) (P (reference δ) s N / 2) * (2:ℝ)^s ≤ r := by
  obtain ⟨u,hu,h⟩ := reference_bounds
  refine ⟨u,hu,fun δ hd hd' => ?_⟩
  obtain ⟨C,hC,hS,hz⟩ := h δ hd hd'
  obtain ⟨t,ht,hp⟩ := scalar_pair_of hC hS hz
  refine ⟨t,ht,?_⟩
  filter_upwards [degree_top.eventually hp] with b hb
  have hj := (degree_spec b).1.trans_lt (degree_spec b).2
  refine ⟨?_, ?_, hb⟩
  · have ho := ScalarObstruction.shift_optimum (zero_lt_one.trans_le ht)
      (by positivity : 0 < (16:ℕ)^(degree b)) (triangular.sameInfo (degree b))
      (expansion (degree b)) (C_periodic (degree b))
    rw [(degree_spec b).1] at ho
    have he : (fun n => Z (degree b) n + ScalarObstruction.R t (degree b) n) =
        fun n => FiberMinimax.topResidual scales coeff (degree b) Power.normalized n +
          ScalarObstruction.R t (degree b) n :=
      funext fun n => congrArg (· + ScalarObstruction.R t (degree b) n) (Z_eq _ n)
    rw [he]
    exact ho
  · rw [ScalarObstruction.shift_floor]
    exact floor_eq hj

end
end A002956.Joint
