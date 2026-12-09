import Rigidity
import FloorTransfer
import Excursion

/-! # The arithmetic floor on every tail

The obstruction at the first unseen prime power persists on every tail.
Its excess is bounded by the next uniform remainder times N^(-1/4).
The comparison is simultaneous in the depth and the lower endpoint.
-/
namespace A002956.Joint
noncomputable section
open Filter Real Minimax Minimax.A002956Result PolarEnvelope
open scoped Topology

variable {s N : ℕ}

theorem missing_at_jump (hc : Design.cost s < Design.cost (s+1)) :
    IsLeast (Missing (Design.design s)) (s+1) :=
  Triangular.at_cut (Nat.succ_pos s) hc _ (Design.card_design s).le (Design.design_covers s)

/-- Every tail sees the same recurrent coefficient radius. -/
theorem floor_eq (hc : Design.cost s < Design.cost (s+1)) :
    _root_.Joint.radius (observe (Design.design s)) (Power.C Minimax.A002956Result.rows s) N =
      sharp (s+1) := by
  rw [_root_.Joint.radius_of_returns (profile_returns (Design.design_pos s) s)]
  have h0 := Design.design_pos s
  have hfin := (Design.design s).finite_toSet
  have h := FiberMinimax.periodic_observation_minimax (separated s) (expansion s)
    (fun i _ => C_periodic i) (observe_periodic h0)
    ((recovery hfin s).mpr (Design.design_covers s))
  exact h.unique (fixed hfin h0 (missing_at_jump hc))

/-- The next scaled residual is the deviation from the current coefficient,
multiplied by the fourth root of the input. -/
theorem Z_step (s : ℕ) {n : ℕ} (hn : 0 < n) :
    (Z s n - Power.C Minimax.A002956Result.rows s n) * X n = Z (s+1) n := by
  have h : X n ≠ 0 := by unfold X; positivity
  rw [Z, Z, ArithmeticLaw.residual, ArithmeticLaw.residual, Finset.sum_range_succ]
  generalize (∑ k ∈ Finset.range s, Power.C Minimax.A002956Result.rows k n * Power.x n ^ k) = t
  rw [ArithmeticLaw.x_inv, inv_pow, pow_succ]
  field_simp
  ring

theorem Z_le_H (s n : ℕ) : |Z s n| ≤ maxError scaledResidual s := by
  obtain ⟨B,hB⟩ := Z_bounded s
  rw [abs_Z,maxError]
  refine le_csSup ⟨B,?_⟩ ⟨n,rfl⟩
  rintro _ ⟨i,rfl⟩
  rw [← abs_Z]
  exact hB i

theorem floor_bound (hc : Design.cost s < Design.cost (s+1)) (hN : 0 < N) :
    sharp (s+1) ≤ E s N ∧
      E s N ≤ sharp (s+1) + maxError scaledResidual (s+1) / X N := by
  obtain ⟨q,hq,hp⟩ := C_periodic s
  obtain ⟨B,hB⟩ := _root_.Joint.periodic_bound hq hp
  rw [← floor_eq (N:=1) hc]
  apply _root_.Joint.near_limit (profile_returns (Design.design_pos s) s) (Z_limit s) hB
  intro n hn
  have h : 0 < X N := by unfold X; positivity
  have hm : X N ≤ X n := sqrt_le_sqrt (sqrt_le_sqrt (by exact_mod_cast hn))
  apply (le_div_iff₀ h).mpr
  apply (mul_le_mul_of_nonneg_left hm (abs_nonneg _)).trans
  rw [← abs_of_pos (h.trans_le hm), ← abs_mul, Z_step s (hN.trans_le hn)]
  exact Z_le_H _ _

theorem floor_limit (hc : Design.cost s < Design.cost (s+1)) :
    Tendsto (E s) atTop (𝓝 (sharp (s+1))) := by
  have h := (ArithmeticLaw.root4_tendsto.const_div_atTop (maxError scaledResidual (s+1))).const_add
    (sharp (s+1))
  rw [add_zero] at h
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h
    ((eventually_gt_atTop 0).mono fun _ hn => (floor_bound hc hn).1)
    ((eventually_gt_atTop 0).mono fun _ hn => (floor_bound hc hn).2)

/-- Uniform arithmetic regime with budget and tail both free to vary. -/
theorem floor_joint {ι : Type*} {l : Filter ι} {d M : ι → ℕ}
    (hc : ∀ᶠ i in l, Design.cost (d i) < Design.cost (d i+1))
    (hM : ∀ᶠ i in l, 0 < M i)
    (hsmall : Tendsto (fun i => maxError scaledResidual (d i+1) /
        (X (M i) * sharp (d i+1))) l (𝓝 0)) :
    Tendsto (fun i => E (d i) (M i) / sharp (d i+1)) l (𝓝 1) := by
  have hh := hsmall.const_add 1
  rw [add_zero] at hh
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hh ?_ ?_
  · filter_upwards [hc,hM] with i hi hm
    exact (one_le_div (sharp_pos (missing_at_jump hi))).mpr (floor_bound hi hm).1
  · filter_upwards [hc,hM] with i hi hm
    have hp := sharp_pos (missing_at_jump hi)
    have hb := div_le_div_of_nonneg_right (floor_bound hi hm).2 hp.le
    rwa [add_div,div_self hp.ne',div_div] at hb

end
end A002956.Joint
