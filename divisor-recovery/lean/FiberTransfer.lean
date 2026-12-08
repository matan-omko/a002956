import Sample
import AsymptoticMinimax

/-!
# Optimal asymptotic prediction from observations

Under joint recurrence of the coefficient data, lower coefficients must be
observable exactly. The first unresolved coefficient has the same minimax
radius as the ordinary absolute-error problem on its observation fibers.
-/

namespace FiberMinimax
open AsymptoticMinimax Filter Topology
noncomputable section

variable {X Y : Type*} {obs : X → Y} {f : X → ℝ} {r : ℝ}
  {L : Filter X} {p c : ℕ → X → ℝ} {s : ℕ}

/-- No regularity or linearity restrictions are imposed on the predictor. -/
def Factors (obs : X → Y) (v : X → ℝ) : Prop :=
  ∀ x y, obs x = obs y → v x = v y

/-- Each coefficient vector can be approached along its own observation fiber. -/
def Returns (L : Filter X) (s : ℕ) (c : ℕ → X → ℝ) (obs : X → Y) : Prop :=
  ∀ x, ∃ F : Filter X, F.NeBot ∧ F ≤ L ∧ (∀ᶠ y in F, obs y = obs x) ∧
    ∀ i ≤ s, Tendsto (c i) F (𝓝 (c i x))

theorem Returns.recurrent (h : Returns L s c obs) (b : ℕ → X → ℝ)
    (hb : ∀ i ≤ s, Factors obs (b i)) : Recurrent L s c b := by
  intro x
  obtain ⟨F,hF,hFL,ho,hc⟩ := h x
  refine ⟨F,hF,hFL,fun i hi => (hc i hi).sub ?_⟩
  exact tendsto_const_nhds.congr' (ho.mono fun y e => (hb i hi y x e).symm)

theorem observation_iff (hp : Scale L p s) (hf : Fits L p s f c)
    (hr : ∀ b, (∀ i ≤ s, Factors obs (b i)) → Recurrent L s c b) :
    (∃ u, Uses L p s u (fun _ => Factors obs) ∧ AtMost L (p s) f u r) ↔
      (∀ i < s, Factors obs (c i)) ∧
      ∀ x y, obs x = obs y → |c s x - c s y| ≤ 2 * r := by
  rw [approximation_iff hp hf hr]
  apply and_congr_right
  intro _
  constructor
  · rintro ⟨v,hv,he⟩ x y e
    refine (abs_sub_le (c s x) (v x) (c s y)).trans ?_
    rw [two_mul]
    exact add_le_add (he x) (by rw [hv x y e,abs_sub_comm]; exact he y)
  · intro h
    obtain ⟨g,hg⟩ := (feasible_iff obs (c s) r).2 h
    exact ⟨fun x => g (obs x),fun _ _ e => congrArg g e,hg⟩

/-- For a recurrent observation problem with observable lower terms the
optimal asymptotic error is attained at half the fiber oscillation. -/
theorem observation_minimax [Nonempty X] (hp : Scale L p s) (hf : Fits L p s f c)
    (hr : ∀ b, (∀ i ≤ s, Factors obs (b i)) → Recurrent L s c b)
    (hlow : ∀ i < s, Factors obs (c i)) (hb : BddAbove (gaps obs (c s))) :
    IsLeast {r | ∃ u, Uses L p s u (fun _ => Factors obs) ∧ AtMost L (p s) f u r}
      (radius obs (c s)) := by
  have h := minimax obs (c s) hb
  exact ⟨(observation_iff hp hf hr).2 ⟨hlow,(feasible_iff _ _ _).1 h.1⟩,
    fun r h' => h.2 ((feasible_iff _ _ _).2 ((observation_iff hp hf hr).1 h').2)⟩

section Periodic
variable {obs : ℕ → Y} {p c : ℕ → ℕ → ℝ} {f : ℕ → ℝ}

theorem recurrent_of_periodic
    (hc : ∀ i ≤ s, ∃ t : ℕ, 0 < t ∧ Function.Periodic (c i) t)
    (ho : ∃ t : ℕ, 0 < t ∧ Function.Periodic obs t)
    (b : ℕ → ℕ → ℝ) (hb : ∀ i ≤ s, Factors obs (b i)) : Recurrent atTop s c b := by
  obtain ⟨t,ht,hper⟩ := ho
  exact recurrent_periodic hc (fun i hi => ⟨t,ht,fun x => hb i hi _ _ (hper x)⟩)

theorem periodic_observation_iff (hp : Scale atTop p s) (hf : Fits atTop p s f c)
    (hc : ∀ i ≤ s, ∃ t : ℕ, 0 < t ∧ Function.Periodic (c i) t)
    (ho : ∃ t : ℕ, 0 < t ∧ Function.Periodic obs t) :
    (∃ u, Uses atTop p s u (fun _ => Factors obs) ∧ AtMost atTop (p s) f u r) ↔
      (∀ i < s, Factors obs (c i)) ∧
      ∀ x y, obs x = obs y → |c s x - c s y| ≤ 2 * r :=
  observation_iff hp hf (recurrent_of_periodic hc ho)

theorem periodic_observation_minimax (hp : Scale atTop p s) (hf : Fits atTop p s f c)
    (hc : ∀ i ≤ s, ∃ t : ℕ, 0 < t ∧ Function.Periodic (c i) t)
    (ho : ∃ t : ℕ, 0 < t ∧ Function.Periodic obs t)
    (hlow : ∀ i < s, Factors obs (c i)) :
    IsLeast {r | ∃ u, Uses atTop p s u (fun _ => Factors obs) ∧ AtMost atTop (p s) f u r}
      (radius obs (c s)) := by
  apply observation_minimax hp hf (recurrent_of_periodic hc ho) hlow
  obtain ⟨t,ht,hper⟩ := hc s le_rfl
  exact periodic_bounded_gaps obs ht hper

/-- A sharp bound and one pair witnessing it evaluate the minimax constant
when the top coefficient has one unknown direction modulo observations. -/
theorem periodic_minimax_of_gap {a D : ℝ} {w : ℕ → ℝ}
    (hp : Scale atTop p s) (hf : Fits atTop p s f c)
    (hc : ∀ i ≤ s, ∃ t : ℕ, 0 < t ∧ Function.Periodic (c i) t)
    (ho : ∃ t : ℕ, 0 < t ∧ Function.Periodic obs t)
    (hlow : ∀ i < s, Factors obs (c i))
    (htop : ∀ x y, obs x = obs y → c s x - c s y = a * (w x - w y))
    (hbound : ∀ x y, obs x = obs y → |w x - w y| ≤ D)
    (hwit : ∃ x y, obs x = obs y ∧ |w x - w y| = D) :
    IsLeast {r | ∃ u, Uses atTop p s u (fun _ => Factors obs) ∧ AtMost atTop (p s) f u r}
      (|a| * D / 2) := by
  constructor
  · refine (periodic_observation_iff hp hf hc ho).2 ⟨hlow,?_⟩
    intro x y e
    rw [htop x y e,abs_mul]
    exact (mul_le_mul_of_nonneg_left (hbound x y e) (abs_nonneg a)).trans (by linarith)
  · intro r hr
    obtain ⟨x,y,e,he⟩ := hwit
    have h := ((periodic_observation_iff hp hf hc ho).1 hr).2 x y e
    rw [htop x y e,abs_mul,he] at h
    linarith

end Periodic
end
end FiberMinimax
