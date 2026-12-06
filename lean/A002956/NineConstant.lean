import A002956.Leading

namespace A002956.SecondOrder
open Elementary Leading Real
noncomputable section

/-- After scaling by the principal term all powers of π cancel. -/
theorem row_constant {g : ℕ} (hg : 0 < g) :
    (g:ℝ)^(colorOrder g+1) * (coeff g 0 * amplitude g) / K =
      coeff g 0 * (g:ℝ)^(((g:ℝ)+2)/2) / (24:ℝ)^colorOrder g := by
  have gp : (0:ℝ) < g := by exact_mod_cast hg
  have hr : √(2*π*H g) = √(2*π*H 1) * (g:ℝ)^(1/4:ℝ) := by
    rw [show 2*π*H g = 2*π*H 1 * √g by simp [H]; ring, Real.sqrt_mul (by unfold H; positivity),
      Real.sqrt_eq_rpow (√(g:ℝ)), Real.sqrt_eq_rpow (g:ℝ),← Real.rpow_mul gp.le]
    norm_num
  have ha : (g:ℝ)^(colorOrder g+1)*(g:ℝ)^A g =
      (g:ℝ)^(((g:ℝ)+2)/2)*(g:ℝ)^(1/4:ℝ) := by
    rw [← Real.rpow_add gp,← Real.rpow_add gp]
    congr 1
    unfold colorOrder A
    ring
  have hk : K = 2*π / √(2*π*H 1) * (1/24) := by
    rw [← amplitude_one,amplitude,lead,show B 1 = 1 by norm_num [B,colorOrder]]
    simp
  rw [hk,amplitude,lead,hr,B,Real.rpow_add (by norm_num : (0:ℝ)<1/24),
    Real.rpow_one,Real.div_rpow (by norm_num : (0:ℝ)≤1) (by norm_num : (0:ℝ)≤24),
    Real.one_rpow]
  have hp : 0 < √(2*π*H 1) := by unfold H; positivity
  have aux (a b c d e f p q : ℝ) (he : 0 < e) (hf : 0 < f) (hp : 0 < p) (hq : 0 < q)
      (hab : a*b = d*e) :
      a*(c*(2*p*b/(f*e)*(1/q*(1/24))))/(2*p/f*(1/24)) = c*d/q := by
    field_simp
    linear_combination (48*c*p*f*q) * hab
  exact aux _ _ _ _ _ _ _ _ (by positivity) hp Real.pi_pos (by positivity) ha

theorem nine_constant :
    (9:ℝ)^(colorOrder 9+1) * (Leading.coeff 9 0 * Leading.amplitude 9) / Leading.K =
      623295/64 := by
  have h9 : (9:ℝ)^(11/2:ℝ) = (3:ℝ)^11 := by
    rw [show (9:ℝ) = 3^2 by norm_num, ← Real.rpow_natCast_mul (by norm_num : (0:ℝ) ≤ 3)]
    norm_num
  have he := row_constant (g:=9) (by decide)
  rw [show colorOrder 9 = (2:ℝ) by norm_num [colorOrder]] at *
  norm_num [coeff,moments,show ((9:ℝ)+2)/2 = 11/2 by norm_num,h9] at he ⊢
  exact he

theorem nine_const_gt :
    9 < (9:ℝ)^(colorOrder 9+1) * (Leading.coeff 9 0 * Leading.amplitude 9) / Leading.K := by
  rw [nine_constant]
  norm_num

end
end A002956.SecondOrder
