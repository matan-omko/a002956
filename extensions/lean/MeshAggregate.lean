import MeshLift
import Aggregate

namespace A002956.Power.Gevrey
open Finset Real Elementary

/-- Full uniform elementary-to-power estimate on the entire adaptive band. -/
theorem adaptive_elementary {a : ℕ → ℕ → ℝ} (ha : Local a) {m n : ℕ}
    (hm : 0 < m) (hn : 32 * (m:ℝ) ≤ Real.sqrt n)
    {h : ℕ → ℕ} (hh : ∀ g, 0<g → g ≤ m → m ≤ g*h g ∧ g*h g ≤ 3*m) :
    |EvenStep.series h m (Deep.elementary m) n / Leading.main n -
      trunc (C a) (m-1) n| ≤ (6144 * (exp 13 * 18) * (Real.sqrt m * x n))^m := by
  have hp : 0 < n := by
    by_contra! h
    have hmp : (0:ℝ) < m := by positivity
    rw [show n=0 by omega,Nat.cast_zero,Real.sqrt_zero] at hn
    linarith
  rw [mesh_series_eq h m hp]
  refine aggregate (a:=a) hm hn (by positivity : 0 ≤ exp 13 * 18)
    (P:=fun g q => meshLocal g ((m-g)/2) (h g) q) ?_
  intro g q hg hgm hq hx
  exact band_tail ha hg hgm hq (hh g hg hgm).1 (hh g hg hgm).2 hx

theorem rounded_elementary {a : ℕ → ℕ → ℝ} (ha : Local a) {m n : ℕ}
    (hm : 0 < m) (hn : 32 * (m:ℝ) ≤ Real.sqrt n) :
    |EvenStep.series (EvenStep.rounded m) m (Deep.elementary m) n / Leading.main n -
      trunc (C a) (m-1) n| ≤ (6144 * (exp 13 * 18) * (Real.sqrt m * x n))^m := by
  refine adaptive_elementary ha hm hn fun g hg hgm => ⟨EvenStep.rounded_lower m hg, ?_⟩
  have := EvenStep.rounded_upper m hg
  omega

end A002956.Power.Gevrey
