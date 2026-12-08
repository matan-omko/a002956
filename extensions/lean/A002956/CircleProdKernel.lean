import A002956.CircleProdHol
import Mathlib.Analysis.SpecialFunctions.Integrals

namespace A002956.Circle
open Filter Topology Finset MeasureTheory
noncomputable section

theorem vertical_re (t θ : ℝ) : ((t:ℂ) + θ * Complex.I).re = t := by simp

theorem continuous_P_vertical {t : ℝ} (ht : 0<t) :
    Continuous (fun θ : ℝ => P ((t:ℂ)+θ*Complex.I)) := by
  apply continuous_iff_continuousAt.mpr
  intro θ
  apply ContinuousAt.comp (f:=fun u : ℝ => (t:ℂ)+u*Complex.I) (g:=P)
  · exact (differentiableAt_P (by rwa [vertical_re])).continuousAt
  · fun_prop

theorem continuous_partial_vertical (N : ℕ) {t : ℝ} (ht : 0<t) :
    Continuous (fun θ : ℝ => partialP N ((t:ℂ)+θ*Complex.I)) := by
  unfold partialP
  refine continuous_finset_prod _ fun j _ => Continuous.inv₀ (by fun_prop) ?_
  intro θ
  exact euler_ne (by rwa [vertical_re]) j

theorem continuous_kernel (g m : ℕ) {t : ℝ} (ht : 0<t) :
    Continuous (fun θ : ℝ => Complex.exp ((m:ℂ) * ((t:ℂ) + θ * Complex.I)) *
      P ((t:ℂ)+θ*Complex.I)^g) :=
  Continuous.mul (by fun_prop) ((continuous_P_vertical ht).pow g)

theorem integrable_kernel (g m : ℕ) {t : ℝ} (ht : 0<t) :
    IntervalIntegrable (fun θ : ℝ => Complex.exp ((m:ℂ) * ((t:ℂ) + θ * Complex.I)) *
      P ((t:ℂ)+θ*Complex.I)^g) volume (-Real.pi) Real.pi :=
  (continuous_kernel g m ht).intervalIntegrable _ _

end
end A002956.Circle
