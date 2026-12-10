import PaperII
import RawFloor
import RawList
import LinearType
import ConditionalShape

/-! # The ordinary remainder and optimal recovery from one approximation

At every order the zero decoder costs exactly the ordinary tail error.
At a cost increase, the same profile estimates every decoder to a tolerance
relative to the minimum. This includes every positive integer cutoff. -/
namespace A002956.Joint
noncomputable section
open Filter Real Minimax Minimax.A002956Result PolarEnvelope _root_.Joint

theorem reading_bounded {S : Finset ℕ} (hS : 0 ∉ S) (N : ℕ)
    (d : (↥(S : Set ℕ) → ℝ) → ℝ) : BoundedDecoder (observe S) N d := by
  obtain ⟨p,hp,hw⟩ := observe_periodic hS
  obtain ⟨B,hB⟩ := periodic_bound (c:=fun n => d (observe S n)) hp (fun n => congrArg d (hw n))
  exact ⟨B,fun n _ => hB n⟩

theorem two_errors (s N : ℕ) :
    let W := observe (Design.design s)
    decoderLoss W (Z s) N (fun _ => 0) = raw s N ∧
    IsLeast (Set.range (decoderLoss W (Z s) N)) (E s N) := by
  obtain ⟨B,hB⟩ := Z_bounded s
  have h := decoderLoss_min (observe (Design.design s)) (N:=N) (fun n _ => hB n)
  obtain ⟨d,_,hd⟩ := h.1
  refine ⟨decoderLoss_zero _ _ _, ⟨d,hd⟩, ?_⟩
  rintro _ ⟨f,rfl⟩
  exact h.2 ⟨f,reading_bounded (Design.design_pos s) N f,rfl⟩

/-- On a jump the conditional intervals of the model have two explicit
arithmetic endpoints with just the finite samples adjoined. -/
theorem model_endpoints (G : ℕ → ℝ) {s : ℕ} (hj : Design.cost s < Design.cost (s+1))
    (N j : ℕ) :
    let W := observe (Design.design s)
    stateLo W (profileModel G s) N (W j) =
      sInf (edgeSet W (residualOf G s) (lowerC s) N (finish s) j) ∧
    stateHi W (profileModel G s) N (W j) =
      sSup (edgeSet W (residualOf G s) (upperC s) N (finish s) j) := by
  obtain ⟨p,hp,hper⟩ := C_periodic s
  obtain ⟨B,hB⟩ := periodic_bound hp hper
  exact list_endpoints (profile_returns (Design.design_pos s) s) hB
    (fun _ v r => unread_iff hj v r) j

/-- The tolerance is absolute, simultaneous in the observation set,
the realized state and the decoder. -/
def Accuracy (G : ℕ → ℝ) (s N : ℕ) (ε : ℝ) : Prop :=
  |raw s N - modelRaw G s N| ≤ ε ∧
  ∀ S : Finset ℕ, 0 ∉ S →
    let W := observe S
    (∀ d, |decoderLoss W (Z s) N d - decoderLoss W (profileModel G s) N d| ≤ ε) ∧
    (∀ y, Realized W N y →
      Metric.hausdorffDist (stateInterval W (Z s) N y)
        (stateInterval W (profileModel G s) N y) ≤ ε)

theorem accuracy_of {s N : ℕ} {ε : ℝ} {G : ℕ → ℝ}
    (h : ∀ n, N ≤ n → |Z s n - profileModel G s n| ≤ ε) : Accuracy G s N ε := by
  obtain ⟨B,hB⟩ := Z_bounded s
  have ha (S : Finset ℕ) := interval_transfer (observe S) (fun n _ => hB n) h
  exact ⟨raw_error_of h, fun S hS =>
    ⟨fun d => (ha S).2.1 d (reading_bounded hS N d), (ha S).2.2⟩⟩

theorem interval_scheme {G : ℕ → ℝ} {C : ℝ} (hc : 0 < C)
    (hg : ∀ s : ℕ, 0 < s → ∀ n : ℕ, 0 < n →
      X n ^ s * |Power.normalized n - G n| ≤ (C * √(s:ℝ))^s) :
    ∃ D : ℝ, 0 < D ∧ ∀ᶠ s : ℕ in atTop, ∀ N : ℕ, 0 < N →
      Accuracy G s N (rate D s * raw s N) ∧
      (Design.cost s < Design.cost (s+1) → Accuracy G s N (rate D s * E s N)) := by
  obtain ⟨D,hD,h⟩ := stable_all hc hg
  refine ⟨D,hD,?_⟩
  filter_upwards [h, eventually_gt_atTop 0] with s hs hs' N hN
  exact ⟨accuracy_of (hs N hN _ (E_le_raw s N) (raw_floor hs' N)),
    fun hj => accuracy_of (hs N hN _ le_rfl ((floor_growth hs').trans (floor_bound hj hN).1))⟩

theorem uniform_intervals :
    ∃ u : ℝ, 0 < u ∧ ∀ δ : ℝ, 0 < δ → δ ≤ u →
      ∃ D : ℝ, 0 < D ∧ ∀ᶠ s : ℕ in atTop, ∀ N : ℕ, 0 < N →
        Accuracy (proxy δ) s N (rate D s * raw s N) ∧
        (Design.cost s < Design.cost (s+1) → Accuracy (proxy δ) s N (rate D s * E s N)) := by
  obtain ⟨u,hu,h⟩ := proxy_bounds
  refine ⟨u,hu,fun δ hd hd' => ?_⟩
  obtain ⟨C,hC,hg⟩ := h δ hd hd'
  exact interval_scheme hC hg

theorem Accuracy.relative {s N : ℕ} {G : ℕ → ℝ} {η : ℝ} (hη : 0 ≤ η)
    (ha : Accuracy G s N (η * E s N)) (d : (↥(Design.design s : Set ℕ) → ℝ) → ℝ) :
    let W := observe (Design.design s)
    |decoderLoss W (Z s) N d - decoderLoss W (profileModel G s) N d| ≤
      η * decoderLoss W (Z s) N d :=
  ((ha.2 _ (Design.design_pos s)).1 d).trans (mul_le_mul_of_nonneg_left
    ((two_errors s N).2.2 (Set.mem_range_self d)) hη)

end
end A002956.Joint
