import A002956.ColorBridge
import A002956.MassScale
import A002956.CoefficientGrowth

namespace A002956.Deep
open Descent Elementary Filter Asymptotics LiftedParts
noncomputable section

def err (L n : ℕ) := scale n * (1 / (n:ℝ)^((L:ℝ)/4))

theorem window {g : ℕ} (hg : 0<g) : WindowGrowth g :=
  let growth := Euler.growth Circle.truncation
  window_of_bounds growth.nonneg hg growth.lower (growth.upper g hg)

theorem z_err (L : ℕ) :
    (fun n : ℕ => Z n/(n:ℝ)^(L+1)) =O[atTop] err L := by
  obtain ⟨l,_,hl,_,hu⟩ := ordinary Circle.truncation
  apply isBigO_iff.mpr
  refine ⟨1/l,?_⟩
  filter_upwards [hu,eventually_ge_atTop (1:ℕ)] with n hn h
  have hn1 : (1:ℝ)≤n := by exact_mod_cast h
  have hnp : (0:ℝ)<n := by linarith
  have hphi : (1:ℝ)≤n.totient := by exact_mod_cast Nat.totient_pos.mpr h
  have pp : 0≤partitionPart 1 n := Nat.cast_nonneg _
  have hz := zpos n
  have hr : 0≤err L n := by unfold err scale; positivity
  rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg hr,abs_of_nonneg (by positivity)]
  have he : (n:ℝ)^((L:ℝ)/4) ≤ (n:ℝ)^L := by
    rw [← Real.rpow_natCast]; exact Real.rpow_le_rpow_of_exponent_le hn1 (by linarith [(Nat.cast_nonneg (α:=ℝ) L)])
  have hh := mul_le_mul hn.1 he (by positivity) (by positivity)
  have bound : l*Z n*(n:ℝ)^((L:ℝ)/4) ≤ (n.totient:ℝ)*partitionPart 1 n*n^(L+1) := by
    apply hh.trans
    rw [mul_assoc,← pow_succ']
    exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_left pp hphi) (by positivity)
  unfold err scale
  unfold partitionPart at bound
  field_simp
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith

end
end A002956.Deep
