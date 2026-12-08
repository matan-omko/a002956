import HalfArc
namespace A002956.ArcBessel
open Real
noncomputable section

lemma multiplier_eq {z : ℝ} (hz : 0 < z) : π * multiplier z = √2 * √(π/z) := by
  unfold multiplier
  rw [Real.sqrt_div (by positivity),Real.sqrt_div (by positivity)]
  field_simp
  ring_nf
  rw [Real.sq_sqrt Real.pi_pos.le]
  ring

lemma gaussian_error {z : ℝ} (hz : 1 ≤ z) :
    |halfArc (1/2) z - π * multiplier z * (exp z/2)| ≤ 2 := by
  have hp : 0 < z := by linarith
  rw [arc_half,multiplier_eq hp,show ∀ A B C : ℝ,
    √2*A*B - √2*C*(A/2) = √2*(A*B - A*(C/2)) by intros;ring,abs_mul,abs_of_pos (by positivity : 0<√2)]
  exact (mul_le_of_le_one_right (by positivity) (gaussian_tail hz)).trans
    (by rw [Real.sqrt_le_iff]; norm_num)

lemma half_errors {z : ℝ} (hz : 1 ≤ z) :
    |halfArc (1/2) z - π * series (1/2) z| ≤ 4 ∧
    |halfArc (-(1/2)) z - π * series (-(1/2)) z| ≤ 4 := by
  have hp : 0 < z := by linarith
  have he := abs_le.mp (gaussian_error hz)
  have ht : π * multiplier z * exp (-z) ≤ 4 := by
    rw [multiplier_eq hp]
    apply (mul_le_of_le_one_right (by positivity) (exp_le_one_iff.mpr (by linarith))).trans
    apply (mul_le_mul _ _ (by positivity) (by norm_num : (0:ℝ) ≤ 2)).trans
      (show (2:ℝ)*2 ≤ 4 by norm_num)
    · rw [Real.sqrt_le_iff]; norm_num
    · rw [Real.sqrt_le_iff]
      exact ⟨by norm_num,(div_le_iff₀ hp).mpr (by nlinarith [Real.pi_lt_four])⟩
  have hn : 0 ≤ π * multiplier z * exp (-z) := by rw [multiplier_eq hp]; positivity
  have hm : halfArc (-(1/2)) z = halfArc (1/2) z := by simp only [halfArc,neg_mul,cos_neg]
  rw [hm,series,series,(sum_pos_half hp).tsum_eq,(sum_neg_half hp).tsum_eq,Real.sinh_eq,Real.cosh_eq]
  constructor <;> apply abs_le.mpr <;> constructor <;> linarith

end
end A002956.ArcBessel
