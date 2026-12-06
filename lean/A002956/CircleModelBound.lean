import A002956.CircleModel
namespace A002956.Circle
open Complex Set
noncomputable section

theorem model_bound {g : ℕ} {x b : ℝ} {w : ℂ} (hx : 0 ≤ x) (hw : w ∈ slitPlane)
    (hn : ‖w‖ ≤ 2) (hb : w.re + w⁻¹.re ≤ b) :
    ‖model g x w‖ ≤ (2:ℝ)^g * Real.exp (x/2*b) := by
  rw [model, norm_exp, show (2:ℝ)^g = Real.exp (g * Real.log 2) by rw [Real.exp_nat_mul, Real.exp_log (by norm_num : (0:ℝ)<2)],
    ← Real.exp_add, Real.exp_le_exp]
  have hl := Real.log_le_log (norm_pos_iff.mpr (slitPlane_ne_zero hw)) hn
  have h0 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  rw [inv_re,normSq_apply] at hb
  simp [mul_re, div_re, div_im, log_re, normSq_apply]
  nlinarith [mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg g : (0:ℝ)≤g),
    mul_le_mul_of_nonneg_left hb hx, mul_nonneg (Nat.cast_nonneg g : (0:ℝ)≤g) h0]

theorem model_vertical {g : ℕ} {x y : ℝ} (hx : 0 ≤ x) (hy : y ∈ Set.Icc (0:ℝ) 1) :
    ‖model g x (1+y*Complex.I)‖ ≤ (2:ℝ)^g * Real.exp x := by
  have h := hy.1
  have k := hy.2
  convert model_bound (g:=g) (w:=1+y*I) (b:=2) hx (by simp [mem_slitPlane_iff])
    ((norm_le_abs_re_add_abs_im _).trans (by simp [abs_of_nonneg h]; linarith)) (by
      simp [inv_re, normSq_apply]
      have hh : 1/(1+y*y) ≤ 1 := div_le_self (by norm_num) (by nlinarith)
      rw [one_div] at hh
      linarith) using 3
  ring

theorem model_horizontal {g : ℕ} {x y : ℝ} (hx : 0 ≤ x) (hy : y ∈ Set.Icc (0:ℝ) 1) :
    ‖model g x (y+Complex.I)‖ ≤ (2:ℝ)^g * Real.exp (3*x/4) := by
  have h := hy.1
  have k := hy.2
  convert model_bound (g:=g) (w:=y+I) (b:=3/2) hx (by simp [mem_slitPlane_iff])
    ((norm_le_abs_re_add_abs_im _).trans (by simp [abs_of_nonneg h]; linarith)) (by
      simp [inv_re, normSq_apply]
      have hh : y/(y*y+1) ≤ 1/2 := by
        rw [div_le_iff₀ (by nlinarith : 0 < y*y+1)]
        nlinarith [sq_nonneg (1-y)]
      linarith) using 3
  ring

end
end A002956.Circle
