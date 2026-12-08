import A002956.WatsonProjection
import A002956.Watson

namespace A002956.Watson
open Polynomial CircleArc
noncomputable section

/-- After removing h+1 terms the differential equation has only
one basis term left on its right-hand side. -/
theorem residual (g h : ℕ) :
    op g (R g (h+1)) =
      C (localCoeff g h * ((2*(h:ℝ)+1)^2-((g:ℝ)+2)^2)) * B h := by
  induction h with
  | zero =>
    have he : op g (R g 0) = 0 := by
      rw [R,pow_zero,one_mul,Q,op]
      simpa only [Nat.cast_add,Nat.cast_ofNat] using AllColors.chebyshev_ode (g+2)
    rw [R_next,op_sub,op_C_mul,he,op_B_zero]
    simp only [Nat.cast_zero,mul_zero,zero_add,one_pow,map_mul,map_sub,map_one]
    ring
  | succ h ih =>
    have he := projection g h _ ih
    rw [R_next g (h+1),op_sub,op_C_mul,ih,op_B_succ,← he]
    simp only [Nat.cast_add,Nat.cast_one,map_mul,map_sub]
    ring

theorem localCoeff_succ (g h : ℕ) :
    localCoeff g (h+1) =
      localCoeff g h * ((2*(h:ℝ)+1)^2-((g:ℝ)+2)^2) / ((2*h+1)*(2*h+2)) :=
  (eq_div_iff (by positivity)).mpr (projection g h _ (residual g h))

/-- The coefficients obtained by polynomial division agree at every
order with the classical large-argument modified Bessel coefficients
before multiplication by the Gaussian moments. -/
theorem localCoeff_eq (g h : ℕ) : localCoeff g h = CircleArc.coeff g h := by
  induction h with
  | zero => rw [localCoeff_zero,CircleArc.coeff]
  | succ h ih => rw [localCoeff_succ,CircleArc.coeff,ih]

end
end A002956.Watson
