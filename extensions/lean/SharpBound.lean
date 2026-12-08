import SharpDisk
import A002956.AllColorsTerms
import Mathlib.Data.Complex.ExponentialBounds

namespace A002956.Power.Gevrey
open Elementary Real Finset
noncomputable section
variable {g d L j : ℕ} {U : ℝ} {s z : ℂ}

theorem coefficient_bound (hj : g+2*j ≤ L) (hL : (L:ℝ) ≤ U) :
    |Watson.coefficient g j| ≤ (U^2)^j / (j.factorial:ℝ) := by
  rw [Watson.coefficient_formula,term,abs_mul,abs_div,abs_pow,abs_neg,abs_one,one_pow,
    abs_of_nonneg (by positivity),Finset.abs_prod]

  rw [one_div,inv_mul_eq_div]
  apply div_le_div₀ (by positivity) _ (by positivity) _
  · apply le_trans (b:=∏ _i ∈ range j, U^2)
    · apply prod_le_prod (fun _ _ => abs_nonneg _)
      intro i hi
      have il := mem_range.mp hi
      have ha : (g:ℝ)+2 ≤ U := by
        apply le_trans _ hL
        exact_mod_cast (show g+2 ≤ L by omega)
      have hb : 2*((i:ℝ)+1) ≤ U := by
        apply le_trans _ hL
        exact_mod_cast (show 2*(i+1) ≤ L by omega)
      rw [abs_le]
      constructor <;> nlinarith [sq_nonneg ((g:ℝ)+2),sq_nonneg (2*((i:ℝ)+1)-1),
        Nat.cast_nonneg (α:=ℝ) g,Nat.cast_nonneg (α:=ℝ) i]
    rw [prod_const,card_range]
  · exact le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by norm_num))

theorem exp_bound (L : ℕ) : exp L ≤ 3^L := by
  simpa using (Real.exp_nat_mul 1 L).le.trans
    (pow_le_pow_left₀ (Real.exp_pos _).le (by linarith [Real.exp_one_lt_d9] : exp 1 ≤ 3) L)

theorem count_bound (h : d+1 ≤ L) : ((d+1:ℕ):ℝ) ≤ 2^L := by
  exact_mod_cast h.trans (Nat.lt_two_pow_self (n:=L)).le

theorem sum_bound (hg : 0 < g) (hd : g+2*d ≤ L)
    (hr : 23 ≤ (radicand g s z).re) (hz : ‖z‖ ≤ radius g L) :
    ‖∑ j ∈ range (d+1), (Watson.coefficient g j : ℂ) * arg g s z ^ j‖ ≤ 6^L := by
  have lp : 0 < L := by omega
  have ha : ‖arg g s z‖ ≤ (L:ℝ)⁻¹ := by
    have hh : √g/2 ≤ H g := by
      unfold H
      nlinarith [Real.pi_gt_three,Real.sqrt_nonneg (g:ℝ)]
    have hl : √g ≤ ‖(H g:ℂ)*root g s z‖ := by
      rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by linarith [(H_range hg).1] : 0≤H g)]
      nlinarith [root_norm hr,(H_range hg).1]
    rw [arg,norm_div]
    apply (div_le_div₀ (by unfold radius; positivity) hz (by positivity) hl).trans
    unfold radius
    field_simp
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [show 0 ≤ (L:ℝ)*√g by positivity]
  apply (norm_sum_le _ _).trans
  apply le_trans (b:=∑ _j ∈ range (d+1), (3:ℝ)^L)
  · apply sum_le_sum
    intro j hj
    have ij := mem_range.mp hj
    rw [norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs]
    apply (mul_le_mul (coefficient_bound (show g+2*j≤L by omega) le_rfl)
      (pow_le_pow_left₀ (norm_nonneg _) ha j) (by positivity) (by positivity)).trans
    rw [div_mul_eq_mul_div,←mul_pow,show (L:ℝ)^2*(L:ℝ)⁻¹=L by field_simp; ring]
    exact (Real.pow_div_factorial_le_exp _ (by positivity) _).trans (exp_bound L)
  rw [sum_const,card_range,nsmul_eq_mul]
  apply (mul_le_mul_of_nonneg_right (count_bound (show d+1≤L by omega)) (by positivity : (0:ℝ)≤3^L)).trans
  rw [←mul_pow]
  norm_num

theorem germ_bound (hg : 0 < g) (hd : g+2*d ≤ L) (hs : ‖s‖ ≤ window g L)
    (hz : ‖z‖ ≤ radius g L) : ‖germ g d s z‖ ≤ |lead g| * 18^L := by
  have lp : 0 < L := by omega
  have gp : (0:ℝ) < g := by positivity
  obtain ⟨hr,ha⟩ := disk hg (by omega) hs hz
  obtain ⟨hl,hu⟩ := H_range hg
  have hj : ‖jump g s z‖ ≤ L := by
    rw [jump,norm_div,div_le_iff₀ (by linarith [jump_denom hr])]
    apply le_trans _ (mul_le_mul_of_nonneg_left (jump_denom hr) (Nat.cast_nonneg L))
    rw [norm_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by linarith : 0≤H g)]
    apply (mul_le_mul (mul_le_mul hu ha (norm_nonneg _) (by positivity)) hz (norm_nonneg _)
      (by positivity)).trans
    unfold radius
    field_simp
    rw [div_le_iff₀ (by positivity)]
    nlinarith [congrArg (fun y : ℝ => y*(L:ℝ)^2) (Real.sq_sqrt gp.le),show (0:ℝ) ≤ g*(L:ℝ)^2 by positivity]
  have he : ‖Complex.exp (jump g s z)‖ ≤ 3^L := by
    rw [Complex.norm_exp]
    exact (Real.exp_le_exp.mpr ((Complex.re_le_norm _).trans hj)).trans (exp_bound L)
  have hrp : ‖radicand g s z ^ ((-(B g):ℝ):ℂ)‖ ≤ 1 := by
    rw [Complex.norm_cpow_real]
    apply Real.rpow_le_one_of_one_le_of_nonpos
    · linarith [Complex.re_le_norm (radicand g s z)]
    · unfold B colorOrder; linarith [Nat.cast_nonneg (α:=ℝ) g]
  rw [germ,norm_mul,norm_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs]

  apply (mul_le_mul (mul_le_mul (mul_le_mul le_rfl hrp (norm_nonneg _)
    (abs_nonneg _)) he (norm_nonneg _) (by positivity)) (sum_bound hg hd hr hz)
    (norm_nonneg _) (by positivity)).trans
  rw [mul_one,mul_assoc,←mul_pow]
  norm_num

end
end A002956.Power.Gevrey
