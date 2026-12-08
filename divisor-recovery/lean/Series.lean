import Triangular
import LinearTransfer
import Mathlib.Algebra.BigOperators.Intervals

/-! # A common coefficient model for linear and unrestricted recovery -/
namespace Minimax.Dictionary
open Filter AsymptoticMinimax Finset
noncomputable section
variable (D : Dictionary) (b : ℕ → ℕ → ℝ)

def series (i n : ℕ) : ℝ := ∑ g ∈ Icc 1 (i+1), b i g * D.w g n

theorem series_split (i n : ℕ) :
    D.series b i n = (∑ g ∈ Icc 1 i, b i g * D.w g n) + b i (i+1) * D.w (i+1) n :=
  sum_Icc_succ_top (Nat.succ_pos i) _

theorem series_triangular (hb : ∀ i, b i (i+1) ≠ 0) :
    Triangular D (D.series b) (fun i => b i (i+1)) := by
  refine ⟨hb,fun i x y h => ?_⟩
  have eq : (∑ g ∈ Icc 1 i, b i g * D.w g x) = ∑ g ∈ Icc 1 i, b i g * D.w g y :=
    sum_congr rfl fun g hg => by rw [h g (mem_Icc.mp hg).1 (mem_Icc.mp hg).2]
  rw [series_split,series_split,eq,add_sub_add_left_eq_sub,mul_sub]

variable {p : ℕ → ℕ → ℝ} {s : ℕ} {f : ℕ → ℝ} {S : Set ℕ}

/-- Only the diagonal entry at the first omitted row needs to be nonzero. -/
theorem linear_series (hp : Scale atTop p s) (hf : Fits atTop p s f (D.series b))
    (h0 : 0 ∉ S) (hmiss : s+1 ∉ S) (hbefore : ∀ g, 0 < g → g ≤ s → g ∈ S)
    (hb : b s (s+1) ≠ 0) :
    IsLeast {r | ∃ u, Uses atTop p s u (fun _ => D.Linear S) ∧ AtMost atTop (p s) f u r}
      (|b s (s+1)| * D.radius (s+1)) := by
  refine D.linear_transfer hp hf (Nat.succ_pos s) h0 hmiss ?_ hb ?_ ?_
  · intro d hd _ hne
    exact hbefore d (Nat.pos_of_dvd_of_pos hd (Nat.succ_pos s))
      (Nat.le_of_lt_succ (lt_of_le_of_ne (Nat.le_of_dvd (Nat.succ_pos s) hd) hne))
  · intro i hi
    exact ⟨Icc 1 (i+1), b i, fun g hg =>
      hbefore g (mem_Icc.mp hg).1 ((mem_Icc.mp hg).2.trans hi),rfl⟩
  · refine ⟨Icc 1 s, b s, fun g hg => hbefore g (mem_Icc.mp hg).1 (mem_Icc.mp hg).2,?_⟩
    funext n
    rw [series_split,add_sub_cancel_right]
end
end Minimax.Dictionary
