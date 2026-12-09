import TwoEnds
import Unread
import Floor

/-! # The arithmetic maximum

For each state represented in the finite interval it suffices to add the
two extreme values of the unread coefficient. The exact floor accounts
for every other state. No common period occurs in the formula.
-/
namespace A002956.Joint
noncomputable section
open Minimax Minimax.A002956Result

abbrev coeff (s : ℕ) := Power.C Minimax.A002956Result.rows s

/-- The only input-dependent term of the finite maximum. -/
def compatible (s N T : ℕ) (f : ℕ → ℝ) :=
  sSup (_root_.Joint.liveGaps (observe (Design.design s)) f (lowerC s) (upperC s) N T)

def formula (s N T : ℕ) (f : ℕ → ℝ) : ℝ :=
  max (sharp (s+1)) (compatible s N T f / 2)

theorem formula_eq {s : ℕ} (hj : Design.cost s < Design.cost (s+1))
    (N T : ℕ) (f : ℕ → ℝ) :
    formula s N T f = _root_.Joint.radius (observe (Design.design s))
      (_root_.Joint.cap f (coeff s) T) N := by
  obtain ⟨p,hp,hper⟩ := C_periodic s
  obtain ⟨B,hb⟩ := _root_.Joint.periodic_bound hp hper
  have hh : ∀ n v r, (∀ j, observe (Design.design s) j = observe (Design.design s) n →
      |v - coeff s j| ≤ 2*r) ↔ v - lowerC s n ≤ 2*r ∧ upperC s n - v ≤ 2*r :=
    fun _ v r => unread_iff hj v r
  unfold coeff
  rw [_root_.Joint.anchored_two (profile_returns (Design.design_pos s) s) hb hh,
    floor_eq hj]
  rfl

theorem formula_error {s N T : ℕ} {f : ℕ → ℝ} {δ : ℝ}
    (hj : Design.cost s < Design.cost (s+1))
    (h : ∀ n, N ≤ n → |Z s n - _root_.Joint.cap f (coeff s) T n| ≤ δ) :
    |E s N - formula s N T f| ≤ δ := by
  obtain ⟨B,hB⟩ := Z_bounded s
  rw [formula_eq hj]
  exact _root_.Joint.radius_perturb _ (fun n _ => hB n) h

theorem formula_empty {s N T : ℕ} (hj : Design.cost s < Design.cost (s+1))
    (ht : T ≤ N) (f : ℕ → ℝ) : formula s N T f = sharp (s+1) := by
  rw [formula_eq hj, ← floor_eq (N:=N) hj]
  apply le_antisymm
  · obtain ⟨q,hq,hc⟩ := C_periodic s
    obtain ⟨B,hb⟩ := _root_.Joint.periodic_bound hq hc
    exact (_root_.Joint.anchored_iff (profile_returns (Design.design_pos s) s) hb).mpr
      ⟨le_rfl,fun _ _ hN hT => False.elim (by omega),fun _ _ hN hT => False.elim (by omega)⟩
  · rw [← formula_eq hj, floor_eq hj]
    exact le_max_left _ _

end
end A002956.Joint
