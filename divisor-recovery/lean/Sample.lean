import FiberMinimax
import Mathlib.Algebra.Ring.Periodic
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Order.Interval.Finset.Nat

/-!
# Samples covering the joint states

After subtracting the correct lower terms and dividing by the target scale,
fit one scalar per observed state. A full sample of the limiting joint states
recovers the limiting minimax error up to the uniform residual discrepancy.
The sample can be any family of inputs, including a period or a tail.
-/

namespace FiberMinimax
open Filter Topology
noncomputable section

variable {X Y I : Type*} {obs : X → Y} {f : X → ℝ}

/-- Every pair (observation, target value) occurs in the sample. -/
def Covers (obs : X → Y) (f : X → ℝ) (sample : I → X) : Prop :=
  ∀ x, ∃ i, obs (sample i) = obs x ∧ f (sample i) = f x

/-- One-sided stability only needs the sampled values to be accurate.
Coverage is used to transfer a predictor in the reverse direction. -/
theorem sample_minimax [Nonempty X] (hb : BddAbove (gaps obs f))
    {sample : I → X} (hc : Covers obs f sample) {z : I → ℝ} {ε : ℝ}
    (he : ∀ i, |z i - f (sample i)| ≤ ε) :
    IsLeast {r : ℝ | ∃ g : Y → ℝ, ∀ i, |z i - g (obs (sample i))| ≤ r}
      (radius (obs ∘ sample) z) ∧
    |radius (obs ∘ sample) z - radius obs f| ≤ ε := by
  obtain ⟨x⟩ := ‹Nonempty X›
  obtain ⟨i,_⟩ := hc x
  letI : Nonempty I := ⟨i⟩
  have hu : ∃ g : Y → ℝ, ∀ i, |z i - g ((obs ∘ sample) i)| ≤ ε + radius obs f :=
    ⟨center obs f, fun i => (abs_sub_le _ (f (sample i)) _).trans
      (add_le_add (he i) (center_bound obs f hb _))⟩
  have hb' : BddAbove (gaps (obs ∘ sample) z) := by
    refine ⟨2 * (ε + radius obs f), ?_⟩
    rintro _ ⟨i,j,e,rfl⟩
    exact (feasible_iff _ _ _).1 hu i j e
  have h := minimax (obs ∘ sample) z hb'
  refine ⟨h, ?_⟩
  have hl : radius obs f ≤ ε + radius (obs ∘ sample) z := by
    obtain ⟨g,hg⟩ := h.1
    refine (minimax obs f hb).2 ⟨g, fun x => ?_⟩
    obtain ⟨i,ho,hf⟩ := hc x
    rw [← ho, ← hf]
    exact (abs_sub_le _ (z i) _).trans
      (add_le_add (by rw [abs_sub_comm]; exact he i) (hg i))
  rw [abs_le]
  exact ⟨by linarith, by linarith [h.2 hu]⟩

/-- The sample index sets and their sizes may vary arbitrarily. -/
theorem sample_tendsto [Nonempty X] (hb : BddAbove (gaps obs f))
    {J : Type*} {L : Filter J} {ι : J → Type*} {sample : ∀ j, ι j → X}
    {z : ∀ j, ι j → ℝ} {ε : J → ℝ}
    (hc : ∀ j, Covers obs f (sample j)) (he : ∀ j i, |z j i - f (sample j i)| ≤ ε j)
    (hε : Tendsto ε L (𝓝 0)) :
    Tendsto (fun j => radius (obs ∘ sample j) (z j)) L (𝓝 (radius obs f)) := by
  apply tendsto_iff_dist_tendsto_zero.mpr
  refine squeeze_zero (fun _ => dist_nonneg) (fun j => ?_) hε
  rw [Real.dist_eq]
  exact (sample_minimax hb (hc j) (he j)).2

section Period
variable {obs : ℕ → Y} {f z : ℕ → ℝ} {P : ℕ}

/-- A window of P consecutive terms realizes every joint state whenever
P is a common period. No minimality of P is needed. -/
theorem window_covers (hP : 0 < P) (ho : Function.Periodic obs P)
    (hf : Function.Periodic f P) (N : ℕ) :
    Covers obs f (fun i : Fin P => N + i.val) := by
  intro n
  let d := n + N * P - N
  have hN : N ≤ n + N * P := (Nat.le_mul_of_pos_right N hP).trans (Nat.le_add_left _ _)
  have he : N + d % P + d / P * P = n + N * P := by
    rw [Nat.add_assoc,Nat.mod_add_div']
    exact Nat.add_sub_of_le hN
  refine ⟨⟨d % P,Nat.mod_lt _ hP⟩,?_,?_⟩
  · change obs (N + d % P) = obs n
    rw [← ho.nat_mul (d / P) (N + d % P), Nat.cast_id, he]
    exact ho.nat_mul N n
  · change f (N + d % P) = f n
    rw [← hf.nat_mul (d / P) (N + d % P), Nat.cast_id, he]
    exact hf.nat_mul N n

theorem periodic_bounded_gaps (obs : ℕ → Y) (hP : 0 < P)
    (hf : Function.Periodic f P) : BddAbove (gaps obs f) := by
  obtain ⟨B,hB⟩ := ((Set.finite_Iio P).image (fun n => |f n|)).bddAbove
  refine bounded_gaps obs f (B := B) (fun n => hB ?_)
  refine ⟨n % P,Nat.mod_lt _ hP,?_⟩
  have h := hf.nat_mul (n / P) (n % P)
  rw [Nat.cast_id,Nat.mod_add_div'] at h
  exact congrArg _ h.symm

theorem window_minimax (hP : 0 < P) (ho : Function.Periodic obs P)
    (hf : Function.Periodic f P) (N : ℕ) {ε : ℝ}
    (he : ∀ i : Fin P, |z (N + i.val) - f (N + i.val)| ≤ ε) :
    IsLeast {r : ℝ | ∃ g : Y → ℝ, ∀ i : Fin P,
      |z (N + i.val) - g (obs (N + i.val))| ≤ r}
      (radius (fun i : Fin P => obs (N + i.val)) (fun i => z (N + i.val))) ∧
    |radius (fun i : Fin P => obs (N + i.val)) (fun i => z (N + i.val)) - radius obs f| ≤ ε :=
  sample_minimax (periodic_bounded_gaps obs hP hf) (window_covers hP ho hf N) he

/-- Sliding-window minimax errors converge to the asymptotic radius. -/
theorem window_tendsto (hP : 0 < P) (ho : Function.Periodic obs P)
    (hf : Function.Periodic f P) (he : Tendsto (fun n => z n - f n) atTop (𝓝 0)) :
    Tendsto (fun N : ℕ => radius (fun i : Fin P => obs (N + i.val))
      (fun i => z (N + i.val))) atTop (𝓝 (radius obs f)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨A,hA⟩ := eventually_atTop.mp (Metric.tendsto_nhds.mp he _ (half_pos hε))
  refine eventually_atTop.mpr ⟨A,fun N hN => ?_⟩
  rw [Real.dist_eq]
  apply lt_of_le_of_lt _ (half_lt_self hε)
  apply (window_minimax (z := z) hP ho hf N (ε := ε / 2) ?_).2
  intro i
  have h := hA (N + i.val) (hN.trans (Nat.le_add_right _ _))
  rw [Real.dist_eq,sub_zero] at h
  exact h.le

end Period
end
end FiberMinimax
