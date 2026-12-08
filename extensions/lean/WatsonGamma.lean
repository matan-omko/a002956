import GammaCoeffs
import A002956.AllColorsTerms

/-! # Identifying the gamma moments with the repository's Watson coefficients -/
open Real Finset
noncomputable section
namespace A002956.PositiveStencil

theorem moment_product {s : ℝ} (hs : 0 < s) (k : ℕ) :
    Gamma (s+k)/Gamma s = ∏ i ∈ range k, (s+(i:ℝ)) := by
  induction k with
  | zero => simp [ne_of_gt (Gamma_pos_of_pos hs)]
  | succ k ih =>
    rw [Nat.cast_succ,← add_assoc,Gamma_add_one (by positivity : s+k ≠ 0),prod_range_succ,
      mul_div_assoc,ih,mul_comm]

theorem moment_majorant {s : ℝ} (hs : 0 < s) (L : ℕ) :
    Gamma (s+L)/Gamma s ≤ (s-1+L)^L := by
  rw [moment_product hs]
  calc
    _ ≤ ∏ _i ∈ range L, (s-1+(L:ℝ)) := by
      apply prod_le_prod (by intros; positivity)
      intro i hi
      have he : (i:ℝ)+1 ≤ L := by exact_mod_cast (mem_range.mp hi)
      linarith
    _ = _ := by simp

theorem gamma_watson (g k : ℕ) (z : ℝ) :
    binCoeff (order g-1/2) k * (Gamma (order g+1/2+k)/Gamma (order g+1/2)) / (2*z)^k =
      Watson.coefficient g k / z^k := by
  have hp : 0 < order g+1/2 := by unfold order; positivity
  rw [Watson.coefficient_div,Elementary.term,binCoeff,falling,moment_product hp,
    div_mul_eq_mul_div,← prod_mul_distrib]
  have he : (∏ i ∈ range k, ((i:ℝ)-(order g-1/2))*(order g+1/2+i)) =
      (-1/4:ℝ)^k * ∏ i ∈ range k, (((g:ℝ)+2)^2 - (2*((i:ℝ)+1)-1)^2) := by
    rw [← card_range k,← Finset.prod_const,card_range k,← Finset.prod_mul_distrib]
    apply prod_congr rfl
    intro i _
    unfold order
    ring
  rw [he,div_pow,mul_pow,show (8:ℝ)=4*2 by norm_num,mul_pow,mul_pow]
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring

end A002956.PositiveStencil
