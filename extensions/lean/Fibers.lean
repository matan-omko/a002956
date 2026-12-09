import FiberMinimax
import Mathlib.Algebra.Ring.Periodic
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Tail recovery from persistent observations

The price of a positive excursion is measured from the lowest recurrent
value on its observation fiber. Negative excursions cost at most their
largest depth below the recurrent profile. These estimates are independent
of the observation space, periodicity and asymptotic scale.
-/

namespace Joint
noncomputable section
open Filter
open scoped Topology

variable {α : Type*} {W : ℕ → α} {z c lo hi : ℕ → ℝ}
  {X : ℕ} {B r δ : ℝ}

/-- Recovery at one absolute error tolerance on the entire tail. -/
def Fits (W : ℕ → α) (z : ℕ → ℝ) (X : ℕ) (r : ℝ) : Prop :=
  ∃ f : α → ℝ, ∀ n, X ≤ n → |z n - f (W n)| ≤ r

/-- Half the largest within-fiber oscillation on the tail. -/
def radius (W : ℕ → α) (z : ℕ → ℝ) (X : ℕ) : ℝ :=
  FiberMinimax.radius (fun n : {i : ℕ // X ≤ i} => W n.val) (fun n => z n.val)

theorem fits_iff :
    Fits W z X r ↔ ∀ n m, X ≤ n → X ≤ m → W n = W m → z n - z m ≤ 2*r := by
  have h := FiberMinimax.feasible_iff (fun n : {i : ℕ // X ≤ i} => W n.val)
    (fun n => z n.val) r
  constructor
  · rintro ⟨f,hf⟩ n m hn hm he
    have habs := h.mp ⟨f,fun k => hf k.val k.property⟩ ⟨n,hn⟩ ⟨m,hm⟩ he
    exact (abs_le.mp habs).2
  · intro hgap
    obtain ⟨f,hf⟩ := h.mpr (by
      intro n m he
      exact abs_sub_le_iff.mpr ⟨hgap _ _ n.property m.property he,
        hgap _ _ m.property n.property he.symm⟩)
    exact ⟨f,fun n hn => hf ⟨n,hn⟩⟩

/-- The midpoint of each fiber's infimum and supremum attains the radius. -/
theorem minimax (hz : ∀ n, X ≤ n → |z n| ≤ B) :
    IsLeast {r | Fits W z X r} (radius W z X) := by
  letI : Nonempty {i : ℕ // X ≤ i} := ⟨⟨X,le_rfl⟩⟩
  have h := FiberMinimax.minimax (fun n : {i : ℕ // X ≤ i} => W n.val)
    (fun n => z n.val) (FiberMinimax.bounded_gaps _ _ (fun n => hz n.val n.property))
  obtain ⟨f,hf⟩ := h.1
  refine ⟨⟨f,fun n hn => hf ⟨n,hn⟩⟩,?_⟩
  rintro u ⟨g,hg⟩
  exact h.2 ⟨g,fun n => hg n.val n.property⟩

/-- A lower endpoint need only be approached, never attained. -/
def Persistent (W : ℕ → α) (z lo : ℕ → ℝ) (X : ℕ) : Prop :=
  ∀ n ε, 0 < ε → ∃ m, X ≤ m ∧ W n = W m ∧ z m ≤ lo n + ε

theorem lower (h : Fits W z X r) (hlo : Persistent W z lo X) (n : ℕ) (hn : X ≤ n) :
    z n - lo n ≤ 2*r := by
  apply le_of_forall_sub_le
  intro ε hε
  obtain ⟨m,hm,he,hz⟩ := hlo n ε hε
  linarith [fits_iff.mp h n m hn hm he]

theorem upper (hlo : ∀ n m, W n = W m → lo n = lo m)
    (hδ : ∀ n, X ≤ n → lo n - δ ≤ z n)
    (h : ∀ n, X ≤ n → z n - lo n ≤ 2*r) :
    Fits W z X (r + δ/2) := by
  apply fits_iff.mpr
  intro n m hn hm he
  linarith [hlo n m he, hδ m hm, h n hn]

/-- Largest excess above the recurrent lower endpoint. -/
def price (z lo : ℕ → ℝ) (X : ℕ) : ℝ :=
  sSup {a | ∃ n, X ≤ n ∧ z n - lo n = a}

theorem price_le (h : ∀ n, X ≤ n → z n - lo n ≤ B) : price z lo X ≤ B := by
  apply csSup_le (show {a | ∃ n, X ≤ n ∧ z n - lo n = a}.Nonempty from
    ⟨_,X,le_rfl,rfl⟩)
  rintro _ ⟨n,hn,rfl⟩
  exact h n hn

theorem le_price (h : ∀ n, X ≤ n → z n - lo n ≤ B) (n : ℕ) (hn : X ≤ n) :
    z n - lo n ≤ price z lo X := by
  refine le_csSup ⟨B,?_⟩ ⟨n,hn,rfl⟩
  rintro _ ⟨i,hi,rfl⟩
  exact h i hi

/-- A one-sided comparison, sharp when there are no negative excursions. -/
theorem radius_bounds (hz : ∀ n, X ≤ n → |z n| ≤ B)
    (hlo : ∀ n m, W n = W m → lo n = lo m)
    (hp : Persistent W z lo X) (hδ : ∀ n, X ≤ n → lo n - δ ≤ z n) :
    price z lo X ≤ 2 * radius W z X ∧ 2 * radius W z X ≤ price z lo X + δ := by
  have hm := minimax (W := W) hz
  have hb := lower hm.1 hp
  refine ⟨price_le hb,?_⟩
  have hf := upper (r := price z lo X / 2) hlo hδ (fun n hn => by
    linarith [le_price hb n hn])
  linarith [show radius W z X ≤ price z lo X / 2 + δ / 2 from hm.2 hf]

/-- The two signed excursions give an exact transition even if both matter. -/
theorem excursions_iff (hlo : ∀ n m, W n = W m → lo n = lo m)
    (hhi : ∀ n m, W n = W m → hi n = hi m) :
    Fits W z X r ↔ ∀ n m, X ≤ n → X ≤ m → W n = W m →
      (z n - lo n) + (hi m - z m) - (hi n - lo m) ≤ 2*r := by
  rw [fits_iff]
  constructor <;> intro h n m hn hm he <;>
    linarith [h n m hn hm he,hlo n m he,hhi n m he]

/-- Simultaneous return to the same data at arbitrarily large indices. -/
def Returns (W : ℕ → α) (c : ℕ → ℝ) : Prop :=
  ∀ n N, ∃ m, N ≤ m ∧ W n = W m ∧ c n = c m

theorem periodic_returns {p q : ℕ} (hp : 0 < p) (hq : 0 < q)
    (hw : Function.Periodic W p) (hc : Function.Periodic c q) :
    Returns W c := by
  intro n N
  refine ⟨n + N*q*p, ?_, ?_, ?_⟩
  · exact le_trans ((Nat.le_mul_of_pos_right N hq).trans
      (Nat.le_mul_of_pos_right _ hp)) (Nat.le_add_left _ _)
  · exact (hw.nat_mul (N*q) n).symm
  · rw [mul_right_comm N q p]
    exact (hc.nat_mul (N*p) n).symm

theorem persistent_of_returns (hr : Returns W c)
    (hlim : Tendsto (fun n => z n - c n) atTop (𝓝 0))
    (hlo : ∀ n, ∃ k, W n = W k ∧ c k = lo n) :
    Persistent W z lo X := by
  intro n ε hε
  obtain ⟨k,hk,he⟩ := hlo n
  obtain ⟨N,hN⟩ := eventually_atTop.mp (hlim.eventually (gt_mem_nhds hε))
  obtain ⟨m,hm,hw,hc⟩ := hr k (max X N)
  refine ⟨m,(le_max_left _ _).trans hm,hk.trans hw,?_⟩
  have h : z m - c m < ε := hN m ((le_max_right _ _).trans hm)
  linarith

end
end Joint
