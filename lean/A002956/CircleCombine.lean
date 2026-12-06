import A002956.CircleSaddle

namespace A002956.Circle
open Real
noncomputable section

/-- Put both parts of the vertical integral and the contour deformation
on a single exponentially decaying error scale. -/
theorem combine {g m : ℕ} {C t x a b d : ℝ} (hC : 0 ≤ C) (h : Saddle g m t x)
    (h1 : |a - amp g t * t * d| ≤ C * amp g t * Real.exp x * Real.exp (-1/t))
    (h2 : |b| ≤ Real.pi * (C + 2^g) * amp g t * Real.exp x * Real.exp (-1/(105*t)))
    (h3 : |d - arc g x| ≤ (2:ℝ)^g * Real.exp (3*x/4)) :
    |a + b - amp g t * t * arc g x| ≤
      (C + Real.pi * (C + 2^g) + 2^g) * amp g t * Real.exp x *
        Real.exp (-(min (1/4) (1/(105*c g))*x)) := by
  let y := min (1/4) (1/(105*c g))*x
  have ht := h.tp
  have hx := h.xp
  have ha : 0<amp g t := by unfold amp; positivity
  have hy : y≤1/(105*t) := by
    calc
      _ ≤ 1/(105*c g)*x := mul_le_mul_of_nonneg_right (min_le_right _ _) hx.le
      _ = _ := by rw [← h.tx]; field_simp; ring
  have hy' : y≤1/t := hy.trans (one_div_le_one_div_of_le ht (by linarith))
  have hy'' : y≤x/4 :=
    (mul_le_mul_of_nonneg_right (min_le_left _ _) hx.le).trans_eq (by ring)
  have ea : |a - amp g t * t * d| ≤ C * amp g t * exp x * exp (-y) := by
    apply h1.trans
    exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by rw [neg_div]; exact neg_le_neg hy'))
      (by positivity)
  have eb : |b| ≤ π * (C + 2^g) * amp g t * exp x * exp (-y) := by
    apply h2.trans
    exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by rw [neg_div]; exact neg_le_neg hy))
      (by positivity)
  have ed : |amp g t * t * d - amp g t * t * arc g x| ≤
      2^g * amp g t * exp x * exp (-y) := by
    rw [← mul_sub,abs_mul,abs_of_pos (mul_pos ha ht)]
    calc
      _ ≤ amp g t * ((2:ℝ)^g * exp (x + -y)) := by
        apply mul_le_mul (mul_le_of_le_one_right ha.le (by linarith [h.small]))
          (h3.trans _) (abs_nonneg _) ha.le
        exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by linarith)) (by positivity)
      _ = _ := by rw [exp_add]; ring
  rw [show a + b - amp g t * t * arc g x =
      (a - amp g t * t * d + b) + (amp g t * t * d - amp g t * t * arc g x) by ring]
  exact (abs_add_le _ _).trans
    ((add_le_add ((abs_add_le _ _).trans (add_le_add ea eb)) ed).trans_eq (by unfold y; ring))

end
end A002956.Circle
