import A002956.PartitionScale
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecificLimits.Normed

namespace A002956.Circle
open Finset Filter Topology
noncomputable section

/- The triangle inequality has a quantitative deficit controlled by the
first Fourier harmonic. This avoids taking logarithms of complex numbers. -/
theorem gap_sq (w : ℂ) :
    ‖1-w‖^2 = (1-‖w‖)^2 + 2*(‖w‖-w.re) := by
  rw [Complex.sq_norm,Complex.normSq_sub,Complex.normSq_one,one_mul,Complex.conj_re,
    Complex.normSq_eq_norm_sq]
  ring

theorem factor_gap {w : ℂ} (h : ‖w‖<1) :
    ‖(1-w)⁻¹‖ ≤ ‖(1-(‖w‖:ℂ))⁻¹‖ * Real.exp ((-1/5)*(‖w‖-w.re)) := by
  have hr : 0<1-‖w‖ := sub_pos.mpr h
  have lo : 1-‖w‖ ≤ ‖1-w‖ := by simpa using norm_sub_norm_le (1:ℂ) w
  have hi : ‖1-w‖ ≤ 1+‖w‖ := by simpa using norm_sub_le (1:ℂ) w
  have hA := hr.trans_le lo
  have hB : ‖1-w‖ ≤ 2 := by linarith
  have hX := sub_nonneg.mpr (Complex.re_le_norm w)
  have hR : ‖1-(‖w‖:ℂ)‖ = 1-‖w‖ := by
    rw [← Complex.ofReal_one,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,
      abs_of_pos hr]
  rw [norm_inv,norm_inv,hR,← one_div,← one_div,div_mul_eq_mul_div,one_mul,
    div_le_div_iff₀ hA hr,one_mul]
  apply le_trans _ (mul_le_mul_of_nonneg_right (Real.add_one_le_exp _) hA.le)
  have hD := mul_nonneg (sub_nonneg.mpr lo) (show 0 ≤ 2-(‖1-w‖+(1-‖w‖)) by linarith)
  nlinarith [gap_sq w,mul_nonneg (sub_nonneg.mpr hB) hX]

/-- Summing the deficits only needs a geometric series. The missing constant
terms cancel exactly. -/
theorem gap_sum {q : ℂ} (hq : ‖q‖<1) :
    HasSum (fun j : ℕ => (-1/5 : ℝ) * (‖q^(j+1)‖-(q^(j+1)).re))
      ((-1/5 : ℝ) * ((1-‖q‖)⁻¹-((1-q)⁻¹).re)) := by
  have h := (hasSum_geometric_of_lt_one (norm_nonneg q) hq).sub
    (Complex.hasSum_re (hasSum_geometric_of_norm_lt_one hq))
  have h' := (hasSum_nat_add_iff' 1).mpr h
  simpa only [sum_range_one,pow_zero,Complex.one_re,sub_self,sub_zero,norm_pow] using
    h'.mul_left (-1/5 : ℝ)

theorem product_gap {q : ℂ} (hq : ‖q‖<1)
    (hq' : Multipliable (fun j : ℕ => (1-q^(j+1))⁻¹))
    (hr' : Multipliable (fun j : ℕ => (1-(‖q‖:ℂ)^(j+1))⁻¹)) :
    ‖∏' j : ℕ, (1-q^(j+1))⁻¹‖ ≤
      ‖∏' j : ℕ, (1-(‖q‖:ℂ)^(j+1))⁻¹‖ *
        Real.exp ((-1/5 : ℝ) * ((1-‖q‖)⁻¹-((1-q)⁻¹).re)) := by
  apply le_of_tendsto_of_tendsto' hq'.hasProd.tendsto_prod_nat.norm
    (hr'.hasProd.tendsto_prod_nat.norm.mul (gap_sum hq).tendsto_sum_nat.rexp)
  intro n
  simp only [norm_prod,Real.exp_sum,← prod_mul_distrib]
  apply prod_le_prod (fun _ _ => norm_nonneg _)
  intro i _
  have h : ‖q^(i+1)‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hq (by omega)
  simpa only [norm_pow,Complex.ofReal_pow] using factor_gap h

end
end A002956.Circle
