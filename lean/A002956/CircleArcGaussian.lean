import A002956.CircleArcDefs
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

namespace A002956.CircleArc
open Real MeasureTheory
noncomputable section

def gauss (s : ℝ) := 2/√π * exp (-s^2)
def mom (h : ℕ) := Gamma ((h:ℝ)+1/2) / √π

theorem gauss_pos (s : ℝ) : 0 < gauss s := by unfold gauss; positivity
theorem mom_pos (h : ℕ) : 0 < mom h :=
  div_pos (Gamma_pos_of_pos (by positivity)) (by positivity)

theorem mom_zero : mom 0 = 1 := by
  rw [mom,Nat.cast_zero,zero_add,Gamma_one_half_eq,div_self (by positivity)]

theorem mom_succ (h : ℕ) : mom (h+1) = ((h:ℝ)+1/2)*mom h := by
  rw [mom,mom,Nat.cast_add,Nat.cast_one,add_right_comm,Gamma_add_one (by positivity :
    (h:ℝ)+1/2≠0),mul_div_assoc]

theorem gamma_moment (h : ℕ) :
    Gamma ((h:ℝ)+1/2) = ∫ s in Set.Ioi (0:ℝ), 2 * (exp (-s^2) * (s^2)^h) := by
  rw [Gamma_eq_integral (by positivity : (0:ℝ)<h+1/2),
    ← integral_comp_rpow_Ioi_of_pos zero_lt_two]
  refine setIntegral_congr_fun measurableSet_Ioi fun s hs => ?_
  have hs' : 0<s := hs
  have he : s*(s^(2:ℝ))^((h:ℝ)+1/2-1)=(s^2)^h := by
    rw [← rpow_mul hs'.le,← Real.rpow_natCast,← Real.rpow_two,← rpow_mul hs'.le]
    calc
      _ = s^(1 + (2:ℝ)*((h:ℝ)+1/2-1)) := by rw [rpow_add hs',rpow_one]
      _ = _ := by congr 1; ring
  rw [smul_eq_mul,show (2:ℝ)-1=1 by norm_num,rpow_one]
  rw [← he,Real.rpow_two]
  ring

theorem moment (h : ℕ) :
    IntegrableOn (fun s => gauss s * (s^2)^h) (Set.Ioi (0:ℝ)) ∧
    (∫ s in Set.Ioi (0:ℝ), gauss s * (s^2)^h) = mom h := by
  constructor
  · have hh : (-1:ℝ)<((2*h:ℕ):ℝ) := by linarith [(Nat.cast_nonneg (α:=ℝ) (2*h))]
    have hi := integrableOn_rpow_mul_exp_neg_rpow hh (one_le_two : (1:ℝ)≤2)
    refine IntegrableOn.congr_fun (Integrable.const_mul hi (2/√π)) ?_ measurableSet_Ioi
    intro s _
    dsimp only
    rw [Real.rpow_natCast,Real.rpow_two,pow_mul,gauss]
    ring
  · rw [mom,gamma_moment,←integral_div]
    refine setIntegral_congr_fun measurableSet_Ioi fun s _ => ?_
    dsimp only [gauss]
    ring

end
end A002956.CircleArc
