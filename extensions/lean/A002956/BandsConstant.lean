import A002956.NineConstant

namespace A002956.Leading

/-- The g=2 specialization of the row constant. -/
theorem second_constant :
    (2:ℝ)^(5/4:ℝ) * (coeff 2 0 * amplitude 2) / K = (32/3:ℝ)^(1/4:ℝ) := by
  have hd := SecondOrder.row_constant (g:=2) (by decide)
  norm_num [coeff,moments,colorOrder,show (1:ℝ)/4+1=5/4 by norm_num] at hd ⊢
  rw [hd,show (32:ℝ)/3=4^4/24 by norm_num,Real.div_rpow (by norm_num) (by norm_num),
    ← Real.rpow_natCast_mul (by norm_num : (0:ℝ)≤4)]
  norm_num

end A002956.Leading
