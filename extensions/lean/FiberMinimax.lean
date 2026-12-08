import Mathlib.Data.Real.Archimedean
import Mathlib.Tactic.Linarith

/-!
# Real predictors from arbitrary observations

All constraints on the prediction at an observation must share a point.
Pairwise compatibility suffices for closed bounded intervals in the real line.
With constant absolute error, the midrange attains half the largest
within-fiber oscillation. Only that oscillation needs to be bounded.
-/

namespace FiberMinimax
noncomputable section

variable {X Y : Type*} (obs : X → Y) (f : X → ℝ)

/-- Values of a real function on an observation fiber. -/
def values (y : Y) : Set ℝ := {v | ∃ x, obs x = y ∧ f x = v}

/-- The observation can obey an interval constraint at every input exactly
when all lower endpoints are below all upper endpoints on each fiber. -/
theorem interval_iff (lo hi : X → ℝ) :
    (∃ g : Y → ℝ, ∀ x, lo x ≤ g (obs x) ∧ g (obs x) ≤ hi x) ↔
      ∀ x y, obs x = obs y → lo x ≤ hi y := by
  constructor
  · rintro ⟨g,h⟩ x y e
    exact (h x).1.trans ((congrArg g e).le.trans (h y).2)
  · intro h
    refine ⟨fun y => sSup (values obs lo y), fun x => ?_⟩
    have hx : lo x ∈ values obs lo (obs x) := ⟨x,rfl,rfl⟩
    have hb : ∀ v ∈ values obs lo (obs x), v ≤ hi x := by
      rintro _ ⟨y,hy,rfl⟩
      exact h y x hy
    exact ⟨le_csSup ⟨_,hb⟩ hx, csSup_le (Set.nonempty_of_mem hx) hb⟩

/-- Pointwise absolute tolerances can be different at each input. -/
theorem variable_iff (r : X → ℝ) :
    (∃ g : Y → ℝ, ∀ x, |f x - g (obs x)| ≤ r x) ↔
      ∀ x y, obs x = obs y → |f x - f y| ≤ r x + r y := by
  constructor
  · rintro ⟨g,h⟩ x y e
    refine (abs_sub_le (f x) (g (obs x)) (f y)).trans (add_le_add (h x) ?_)
    rw [e, abs_sub_comm]
    exact h y
  · intro h
    obtain ⟨g,hg⟩ := (interval_iff obs (fun x => f x - r x) (fun x => f x + r x)).2
      (fun x y e => by linarith [(abs_le.mp (h x y e)).2])
    refine ⟨g, fun x => ?_⟩
    obtain ⟨h₁,h₂⟩ := hg x
    rw [abs_le]
    constructor <;> linarith

theorem feasible_iff (r : ℝ) :
    (∃ g : Y → ℝ, ∀ x, |f x - g (obs x)| ≤ r) ↔
      ∀ x y, obs x = obs y → |f x - f y| ≤ 2 * r := by
  simpa only [two_mul] using variable_iff obs f (fun _ => r)

/-- On each observed fiber use the midpoint of the extreme values.
The value assigned to an unobserved point is immaterial. -/
def center (y : Y) : ℝ := (sInf (values obs f y) + sSup (values obs f y)) / 2

theorem center_le {r : ℝ} (h : ∀ x y, obs x = obs y → |f x - f y| ≤ 2 * r) (x : X) :
    |f x - center obs f (obs x)| ≤ r := by
  have hx : f x ∈ values obs f (obs x) := ⟨x,rfl,rfl⟩
  have hlo : ∀ v ∈ values obs f (obs x), f x - 2*r ≤ v := by
    rintro _ ⟨y,e,rfl⟩
    linarith [(abs_le.mp (h x y e.symm)).2]
  have hhi : ∀ v ∈ values obs f (obs x), v ≤ f x + 2*r := by
    rintro _ ⟨y,e,rfl⟩
    linarith [(abs_le.mp (h y x e)).2]
  have h₁ := le_csInf (Set.nonempty_of_mem hx) hlo
  have h₂ := csInf_le (show BddBelow (values obs f (obs x)) from ⟨_,hlo⟩) hx
  have h₃ := le_csSup (show BddAbove (values obs f (obs x)) from ⟨_,hhi⟩) hx
  have h₄ := csSup_le (Set.nonempty_of_mem hx) hhi
  rw [center, abs_le]
  constructor <;> linarith

def gaps : Set ℝ := {v | ∃ x y, obs x = obs y ∧ |f x - f y| = v}

def radius : ℝ := sSup (gaps obs f) / 2

/-- Bounded targets suffice. A uniform bound on the gaps is weaker. -/
theorem bounded_gaps {B : ℝ} (h : ∀ x, |f x| ≤ B) : BddAbove (gaps obs f) := by
  refine ⟨B+B, ?_⟩
  rintro _ ⟨x,y,_,rfl⟩
  exact (abs_sub _ _).trans (add_le_add (h x) (h y))

theorem center_bound (hb : BddAbove (gaps obs f)) (x : X) :
    |f x - center obs f (obs x)| ≤ radius obs f := by
  apply center_le obs f _ x
  intro i j he
  have h := le_csSup hb (show |f i - f j| ∈ gaps obs f from ⟨i,j,he,rfl⟩)
  unfold radius
  linarith

/-- The least attainable uniform absolute error, even on infinite fibers. -/
theorem minimax [Nonempty X] (hb : BddAbove (gaps obs f)) :
    IsLeast {r : ℝ | ∃ g : Y → ℝ, ∀ x, |f x - g (obs x)| ≤ r} (radius obs f) := by
  refine ⟨⟨center obs f, center_bound obs f hb⟩, ?_⟩
  intro r hr
  have h := (feasible_iff obs f r).1 hr
  obtain ⟨x⟩ := ‹Nonempty X›
  have hne : (gaps obs f).Nonempty := ⟨_,x,x,rfl,rfl⟩
  have hsup : sSup (gaps obs f) ≤ 2*r := by
    apply csSup_le hne
    rintro _ ⟨i,j,e,rfl⟩
    exact h i j e
  unfold radius
  linarith

/-- Differences scaled by the sum of the two individual tolerances.
Choosing `w x = |f x|` for a nowhere zero target gives relative error. -/
def weightedGaps (w : X → ℝ) : Set ℝ :=
  {v | ∃ x y, obs x = obs y ∧ |f x - f y| / (w x + w y) = v}

/-- The exact minimax error for arbitrary positive input-dependent scales. -/
theorem weighted_minimax [Nonempty X] (w : X → ℝ) (hw : ∀ x, 0 < w x)
    (hb : BddAbove (weightedGaps obs f w)) :
    IsLeast {r : ℝ | ∃ g : Y → ℝ, ∀ x, |f x - g (obs x)| ≤ r * w x}
      (sSup (weightedGaps obs f w)) := by
  constructor
  · apply (variable_iff obs f (fun x => sSup (weightedGaps obs f w) * w x)).2
    intro i j e
    rw [← mul_add]
    exact (div_le_iff₀ (add_pos (hw i) (hw j))).1 (le_csSup hb ⟨i,j,e,rfl⟩)
  · intro r hr
    have h := (variable_iff obs f (fun x => r * w x)).1 hr
    obtain ⟨x⟩ := ‹Nonempty X›
    apply csSup_le (show (weightedGaps obs f w).Nonempty from ⟨_,x,x,rfl,rfl⟩)
    rintro _ ⟨i,j,e,rfl⟩
    rw [div_le_iff₀ (add_pos (hw i) (hw j)), mul_add]
    exact h i j e

end
end FiberMinimax
