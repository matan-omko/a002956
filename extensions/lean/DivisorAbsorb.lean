import DivisorCost

/-! # Uniform absorption of the error in the divisor action -/
noncomputable section
namespace A002956.ArithmeticLaw
open Filter Real

/-- The logarithmic uncertainty in one positive summand. -/
def uncertainty (n g : ℕ) : ℝ := (g:ℝ) + log (n:ℝ) + √(n:ℝ) / (g:ℝ)^2

/-- A sufficiently wide gap between the divisor and both endpoints
absorbs the two algebraic errors. The remaining logarithmic error is
uniformly negligible even at the smallest action. -/
theorem absorb_uncertainty {K ε G δ : ℝ} (hk : 0 < K) (he : 0 < ε)
    (hδ : δ * exp (6*K/ε) ≤ 1) (hG : 3*K ≤ ε * pole * G) :
    ∀ᶠ n : ℕ in atTop, ∀ g ∈ small n, G ≤ (g:ℝ) → (g:ℝ) ≤ δ * √(n:ℝ) →
      K * uncertainty n g ≤ ε * cost n g := by
  filter_upwards [log_le_D (show 0 < ε / (3*K) by positivity)] with n hlog
  intro g hg hgG hgδ
  have hp : 0 < (g:ℝ) := by exact_mod_cast small_pos hg
  have pp := pole_pos
  have rr := sqrt_nonneg (n:ℝ)
  have hnr : 0 < √(n:ℝ) := hp.trans_le (Finset.mem_filter.mp hg).2
  have h1 : 6*K/ε ≤ log (√24 * √(n:ℝ) / g) := by
    apply Real.le_log_iff_exp_le (by positivity : 0 < √24 * √(n:ℝ) / g) |>.mpr
    apply (le_div_iff₀ hp).mpr
    calc
      _ ≤ exp (6*K/ε) * (δ * √(n:ℝ)) := mul_le_mul_of_nonneg_left hgδ (exp_pos _).le
      _ = (δ * exp (6*K/ε)) * √(n:ℝ) := by ring
      _ ≤ √24 * √(n:ℝ) := mul_le_mul_of_nonneg_right (hδ.trans (by
        rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num)) rr
  have h2 : (g:ℝ)/2 * (6*K/ε) ≤ cost n g := by
    apply (mul_le_mul_of_nonneg_left h1 (by positivity : (0:ℝ) ≤ g/2)).trans
    unfold cost
    exact le_add_of_nonneg_right (by positivity)
  have ht : K * g ≤ ε/3 * cost n g := by
    apply le_trans _ (mul_le_mul_of_nonneg_left h2 (show 0 ≤ ε/3 by positivity))
    exact le_of_eq (by field_simp; ring)
  have hl : K * log (n:ℝ) ≤ ε/3 * cost n g := by
    have h := hlog.trans (mul_le_mul_of_nonneg_left (D_le hg) (by positivity))
    apply (mul_le_mul_of_nonneg_left h hk.le).trans
    exact le_of_eq (by field_simp; ring)
  have hk' : K / g ≤ ε/3 * pole := by
    apply (div_le_iff₀ hp).mpr
    linarith only [hG.trans (mul_le_mul_of_nonneg_left hgG (mul_pos he pp).le)]
  have hr : K * (√(n:ℝ) / (g:ℝ)^2) ≤ ε/3 * cost n g := by
    calc
      _ = K / g * (√(n:ℝ) / g) := by ring
      _ ≤ ε/3 * pole * (√(n:ℝ) / g) := mul_le_mul_of_nonneg_right hk' (by positivity)
      _ = ε/3 * (pole * √(n:ℝ) / g) := by ring
      _ ≤ ε/3 * cost n g := mul_le_mul_of_nonneg_left (pole_le_cost hg) (by positivity)
  unfold uncertainty
  linarith only [ht,hl,hr]

end A002956.ArithmeticLaw
