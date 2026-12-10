import WorstState
import IntervalLaw
import ApproxProfile
import JointResult
import Unread

/-! # Conditional geometry on the two scales

On each observation class the scaled residual contains the recurrent
coefficient range in its closed convex hull. The positive secondary term
therefore determines the upper endpoint to Gevrey accuracy, with the
lower endpoint on the Gevrey scale. Beyond the analytic range both
endpoints approach their recurrent values from outside.
-/

namespace Joint
open Filter
open scoped Topology

/-- Every recurrent value lies in the closed interval, even if unattained. -/
theorem recurrent_inside {α : Type*} {W : ℕ → α} {z c : ℕ → ℝ} {B : ℝ} {N : ℕ}
    (hr : Returns W c) (hl : Tendsto (fun n => z n - c n) atTop (𝓝 0))
    (hz : ∀ n, N ≤ n → |z n| ≤ B) (i : ℕ) :
    stateLo W z N (W i) ≤ c i ∧ c i ≤ stateHi W z N (W i) := by
  have h (ε : ℝ) (hε : 0 < ε) : stateLo W z N (W i) - ε ≤ c i ∧
      c i - ε ≤ stateHi W z N (W i) := by
    obtain ⟨M,hm⟩ := eventually_atTop.mp (Metric.tendsto_nhds.mp hl ε hε)
    obtain ⟨j,hj,hw,hc⟩ := hr i (max N M)
    have hj' := (le_max_left _ _).trans hj
    have he := hm j ((le_max_right _ _).trans hj)
    rw [Real.dist_eq,sub_zero,← hc,abs_lt] at he
    constructor
    · linarith [stateLo_le hz hj' hw.symm]
    · linarith [le_stateHi hz hj' hw.symm]
  exact ⟨le_of_forall_sub_le (fun ε he => (h ε he).1),
    le_of_forall_sub_le (fun ε he => (h ε he).2)⟩

end Joint

namespace A002956.Joint
noncomputable section
open Filter Real Minimax Minimax.A002956Result PolarEnvelope _root_.Joint
open scoped Topology

/-- The height is taken on the very same observation class as the residual. -/
structure Shape (S : ℕ → ℝ) (s N : ℕ) (G : ℝ) : Prop where
  nonneg : ∀ n, 0 ≤ S n
  endpoints : ∀ D : Finset ℕ, 0 ∉ D → ∀ y, Realized (observe D) N y →
    |stateLo (observe D) (Z s) N y| ≤ G ∧
    |stateHi (observe D) (Z s) N y - stateHi (observe D) (Tilt.mass X S s) N y| ≤ G

theorem Shape.hausdorff {S : ℕ → ℝ} {s N : ℕ} {G : ℝ} (h : Shape S s N G)
    {D : Finset ℕ} (hD : 0 ∉ D) {y} (hy : Realized (observe D) N y) :
    Metric.hausdorffDist (stateInterval (observe D) (Z s) N y)
      (Set.Icc 0 (stateHi (observe D) (Tilt.mass X S s) N y)) ≤ G := by
  obtain ⟨B,hB⟩ := Z_bounded s
  have hp : 0 ≤ stateHi (observe D) (Tilt.mass X S s) N y := by
    apply Real.sSup_nonneg
    rintro _ ⟨n,_,_,rfl⟩
    exact mul_nonneg (pow_nonneg (sqrt_nonneg _) _) (h.nonneg n)
  rw [stateInterval,hausdorff_Icc (stateLo_le_stateHi (fun n _ => hB n) hy) hp,
    sub_zero,max_le_iff]
  exact h.endpoints D hD y hy

/-- The bound is uniform over all finite positive observation sets and all tails. -/
theorem conditional_shape :
    ∃ u : ℝ, 0 < u ∧ ∀ δ : ℝ, 0 < δ → δ ≤ u →
      ∃ C : ℝ, 0 < C ∧ ∀ s : ℕ, 0 < s → ∀ N : ℕ,
        Shape (reference δ) s N ((C * √(s:ℝ))^s) := by
  obtain ⟨u,hu,h⟩ := reference_bounds
  obtain ⟨A,ha,hc⟩ := endpoint_bounds
  refine ⟨u,hu,fun δ hd hd' => ?_⟩
  obtain ⟨C,hC,hn,he⟩ := h δ hd hd'
  refine ⟨max A C,ha.trans_le (le_max_left _ _),fun s hs N => ⟨hn,fun D hD y hy => ?_⟩⟩
  obtain ⟨B,hB⟩ := Z_bounded s
  have hz : ∀ n, N ≤ n → |Z s n| ≤ B := fun n _ => hB n
  have hm (n) : |Z s n - Tilt.mass X (reference δ) s n| ≤ (max A C * √(s:ℝ))^s :=
    (he s hs n).trans (pow_le_pow_left₀ (by positivity)
      (mul_le_mul_of_nonneg_right (le_max_right A C) (sqrt_nonneg _)) _)
  refine ⟨abs_le.mpr ⟨le_stateLo hy ?_,?_⟩,(endpoints_perturb hz hy (fun n _ => hm n)).2⟩
  · intro n _ _
    have hp : 0 ≤ Tilt.mass X (reference δ) s n :=
      mul_nonneg (pow_nonneg (sqrt_nonneg _) _) (hn n)
    linarith only [hp,(abs_le.mp (hm n)).1]
  · obtain ⟨i,_,rfl⟩ := hy
    exact (recurrent_inside (profile_returns hD s) (Z_limit s) hz i).1.trans
      ((abs_le.mp (hc s hs i).1).2.trans (pow_le_pow_left₀ (by positivity)
        (mul_le_mul_of_nonneg_right (le_max_left A C) (sqrt_nonneg _)) _))

theorem conditional_relative {d η : ℝ} (hd : d + η < 1/2) :
    ∃ u : ℝ, 0 < u ∧ ∀ δ : ℝ, 0 < δ → δ ≤ u →
      ∀ᶠ b : ℕ in atTop, ∀ N : ℕ, 0 < N → loss (degree b) N ≤ d →
        Shape (reference δ) (degree b) N (exp (-η * Tilt.z (degree b)) * E (degree b) N) := by
  obtain ⟨u,hu,h⟩ := conditional_shape
  refine ⟨u,hu,fun δ hd₀ hd' => ?_⟩
  obtain ⟨C,hC,he⟩ := h δ hd₀ hd'
  filter_upwards [gevrey_before hC hd] with b hb N hn hv
  have h' := he _ (degree_pos b) N
  refine ⟨h'.nonneg,fun D hD y hy => ?_⟩
  have hp := h'.endpoints D hD y hy
  exact ⟨hp.1.trans (hb N hn hv),hp.2.trans (hb N hn hv)⟩

/-- Worst states exist. On every such state the endpoints and midpoint,
divided by the optimum, tend uniformly to 0, 2 and 1 for positive η. -/
theorem worst_shape {d η : ℝ} (hd : d + η < 1/2) :
    ∀ᶠ b : ℕ in atTop, ∀ N : ℕ, 0 < N → loss (degree b) N ≤ d →
      let s := degree b
      let W := observe (Design.design s)
      let e := exp (-η * Tilt.z s)
      (∃ y, Realized W N y ∧ stateRad W (Z s) N y = E s N) ∧
      ∀ y, Realized W N y → stateRad W (Z s) N y = E s N →
        |stateLo W (Z s) N y / E s N| ≤ e ∧
        |stateHi W (Z s) N y / E s N - 2| ≤ e ∧
        |stateMid W (Z s) N y / E s N - 1| ≤ e := by
  obtain ⟨u,hu,h⟩ := conditional_relative hd
  filter_upwards [h u hu le_rfl] with b hb N hn hv
  let s := degree b
  obtain ⟨p,hp,hper⟩ := observe_periodic (Design.design_pos s)
  obtain ⟨B,hB⟩ := Z_bounded s
  refine ⟨exists_worst_state hp hper (fun n _ => hB n),fun y hy he => ?_⟩
  have hE : 0 < E s N :=
    (sharp_pos (missing_at_jump ((degree_spec b).1.trans_lt (degree_spec b).2))).trans_le
      (floor_bound ((degree_spec b).1.trans_lt (degree_spec b).2) hn).1
  have hl := ((hb N hn hv).endpoints _ (Design.design_pos s) y hy).1
  have hu : |stateLo (observe (Design.design s)) (Z s) N y / E s N| ≤ exp (-η * Tilt.z s) := by
    rw [abs_div,abs_of_pos hE,div_le_iff₀ hE]
    exact hl
  refine ⟨hu,?_,?_⟩
  · rw [div_sub' hE.ne',show stateHi (observe (Design.design s)) (Z s) N y -
        E s N * 2 = stateLo (observe (Design.design s)) (Z s) N y by
          unfold stateRad at he; linarith only [he]]
    exact hu
  · rw [div_sub_one hE.ne',show stateMid (observe (Design.design s)) (Z s) N y -
        E s N = stateLo (observe (Design.design s)) (Z s) N y by
          unfold stateRad at he; unfold stateMid; linarith only [he]]
    exact hu

/-- The recurrent interval is always contained in the true interval.
A pointwise tail bound controls both outward displacements. -/
theorem conditional_arithmetic {s N : ℕ} {a : ℝ}
    (hc : Design.cost s < Design.cost (s+1))
    (he : ∀ j, N ≤ j → |Z s j - Power.C Minimax.A002956Result.rows s j| ≤ a) (n : ℕ) :
    let W := observe (Design.design s)
    lowerC s n - a ≤ stateLo W (Z s) N (W n) ∧ stateLo W (Z s) N (W n) ≤ lowerC s n ∧
    upperC s n ≤ stateHi W (Z s) N (W n) ∧ stateHi W (Z s) N (W n) ≤ upperC s n + a := by
  let W := observe (Design.design s)
  have hr := profile_returns (Design.design_pos s) s
  obtain ⟨B,hB⟩ := Z_bounded s
  have hz : ∀ n, N ≤ n → |Z s n| ≤ B := fun n _ => hB n
  obtain ⟨k,hk,hw,_⟩ := hr n N
  have hy : Realized W N (W n) := ⟨k,hk,hw.symm⟩
  obtain ⟨h,⟨i,hi,hlo⟩,j,hj,hhi⟩ := unread_endpoints hc n
  have hl := (recurrent_inside hr (Z_limit s) hz i).1
  have hu := (recurrent_inside hr (Z_limit s) hz j).2
  change observe (Design.design s) i = observe (Design.design s) n at hi
  change observe (Design.design s) j = observe (Design.design s) n at hj
  rw [hlo,hi] at hl
  rw [hhi,hj] at hu
  refine ⟨le_stateLo hy ?_,hl,hu,stateHi_le hy ?_⟩
  · intro l ht hw'
    linarith only [(abs_le.mp (he l ht)).1,(h l hw').1]
  · intro l ht hw'
    linarith only [(abs_le.mp (he l ht)).2,(h l hw').2]

/-- Exponential relative control on every state in the far tail. -/
theorem conditional_far {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ D : ℝ, 1 < D ∧ ∀ᶠ b : ℕ in atTop, ∀ N : ℕ, D^(degree b) ≤ (N:ℝ) → ∀ n : ℕ,
      let s := degree b
      let W := observe (Design.design s)
      let a := ρ^s * sharp (s+1)
      lowerC s n - a ≤ stateLo W (Z s) N (W n) ∧ stateLo W (Z s) N (W n) ≤ lowerC s n ∧
      upperC s n ≤ stateHi W (Z s) N (W n) ∧ stateHi W (Z s) N (W n) ≤ upperC s n + a := by
  obtain ⟨D,hD,h⟩ := late_deviation_rate hρ
  refine ⟨D,hD,?_⟩
  filter_upwards [degree_top.eventually h] with b hb N hN n
  exact conditional_arithmetic ((degree_spec b).1.trans_lt (degree_spec b).2)
    (fun j hj => hb j (hN.trans (by exact_mod_cast hj))) n

end
end A002956.Joint
