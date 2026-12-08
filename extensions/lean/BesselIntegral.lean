import BesselMoments

/-! # Exact beta integral for the positive saddle kernel

The defining series has nonnegative coefficients. Integrating the
cosh series one term at a time recovers precisely these coefficients.
-/
open MeasureTheory Set Real
noncomputable section
namespace A002956.PositiveStencil

theorem gamma_rise {ν : ℝ} (hv : 0 ≤ ν) (k : ℕ) :
    Gamma ((k:ℝ)+ν+1) = Gamma (ν+1)*rise ν k := by
  induction k with
  | zero => simp [rise]
  | succ k ih =>
    rw [Nat.cast_succ,show (k:ℝ)+1+ν+1=(k:ℝ)+ν+1+1 by ring,
      Gamma_add_one (by positivity : (k:ℝ)+ν+1 ≠ 0),ih,rise]
    ring

theorem gamma_even (k : ℕ) :
    Gamma ((k:ℝ)+1/2) * 4^k * k.factorial = √π * (2*k).factorial := by
  induction k with
  | zero => simpa using Gamma_one_half_eq
  | succ k ih =>
    rw [show 2*(k+1)=2*k+1+1 by omega, Nat.factorial_succ (2*k+1),
      Nat.factorial_succ (2*k),Nat.factorial_succ k, Nat.cast_succ,
      show (k:ℝ)+1+1/2=(k:ℝ)+1/2+1 by ring,Gamma_add_one (by positivity),pow_succ]
    push_cast
    linear_combination (4*((k:ℝ)+1/2)*((k:ℝ)+1)) * ih

variable {ν d x z : ℝ}
private def M (ν : ℝ) := Real.sqrt π * Gamma (ν+1/2) / (2 * Gamma (ν+1))
private def piece (ν z : ℝ) (k : ℕ) (t : ℝ) :=
  z^(2*k) / ((2*k).factorial:ℝ) * (t^(2*k)*(1-t^2)^(ν-1/2))

private theorem piece_eq (hv : 0 ≤ ν) (hz : z^2=4*d*x) (k : ℕ) :
    (∫ t in Ioo (0:ℝ) 1, piece ν z k t) = M ν * (coeff ν d k * x^k) := by
  unfold piece
  rw [integral_const_mul,bessel_moment hv, gamma_rise hv,pow_mul,hz,mul_pow,mul_pow]
  have hr : 0 < rise ν k := lt_of_lt_of_le zero_lt_one (rise_one hv k)
  have hΓ := Gamma_pos_of_pos (by positivity : 0 < ν+1)
  unfold M coeff
  have h := gamma_even k
  field_simp at h ⊢
  linear_combination (2*d^k*x^k*Gamma ((ν*2+1)/2)*Gamma (ν+1)*rise ν k) * h

private theorem piece_int (hv : 0 ≤ ν) (k : ℕ) (z : ℝ) :
    IntegrableOn (piece ν z k) (Ioo (0:ℝ) 1) := by
  have hi : IntegrableOn (fun t : ℝ => t^(2*k)*(1-t^2)^(ν-1/2)) (Ioo (0:ℝ) 1) := by
    by_contra hh
    have he := bessel_moment hv k
    rw [integral_undef hh] at he
    have h₁ := Gamma_pos_of_pos (by positivity : 0 < (k:ℝ)+1/2)
    have h₂ := Gamma_pos_of_pos (by positivity : 0 < ν+1/2)
    have h₃ := Gamma_pos_of_pos (by positivity : 0 < (k:ℝ)+ν+1)
    exact (ne_of_lt (by positivity)) he
  exact Integrable.const_mul hi _

theorem kernel_cosh (hv : 0 ≤ ν) (hd : 0 ≤ d) (hx : 0 ≤ x) (hz : z^2=4*d*x) :
    (∫ t in Ioo (0:ℝ) 1, Real.cosh (z*t) * (1-t^2)^(ν-1/2)) =
      (Real.sqrt Real.pi * Real.Gamma (ν+1/2) / (2*Real.Gamma (ν+1))) * kernel ν d x := by
  have hs (t : ℝ) :
      HasSum (fun k => piece ν z k t) (Real.cosh (z*t) * (1-t^2)^(ν-1/2)) := by
    apply ((Real.hasSum_cosh (z*t)).mul_right ((1-t^2)^(ν-1/2))).congr_fun
    intro k
    simp only [piece,mul_pow]
    ring
  have hm := (coeff_summable hv hd x hx).mul_left (M ν)
  have hn : Summable (fun k => ∫ t in Ioo (0:ℝ) 1, ‖piece ν z k t‖) := by
    refine hm.congr fun k => ?_
    rw [← piece_eq hv hz k]
    apply setIntegral_congr_fun measurableSet_Ioo
    intro t ht
    have hp : 0 ≤ 1-t^2 := by nlinarith [ht.1,ht.2]
    have hq : 0 ≤ piece ν z k t := by
      unfold piece
      rw [pow_mul,pow_mul]
      positivity
    exact (Real.norm_of_nonneg hq).symm
  have hi := integral_tsum_of_summable_integral_norm (fun k => piece_int hv k z) hn
  change _ = M ν * _
  rw [kernel,← tsum_mul_left]
  have he (t : ℝ) : (∑' k, piece ν z k t) = Real.cosh (z*t) * (1-t^2)^(ν-1/2) := (hs t).tsum_eq
  simp_rw [piece_eq hv hz,he] at hi
  exact hi.symm

end A002956.PositiveStencil
