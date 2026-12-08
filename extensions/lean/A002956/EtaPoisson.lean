import A002956.EtaSeries

namespace A002956.Circle
open Complex Real Finset
noncomputable section

def etaA (z : ℂ) : ℂ := 3*(z/(2*π))
def etaB (z : ℂ) : ℂ := z/(4*π) + I/2

theorem etaA_pos {z : ℂ} (hz : 0<z.re) : 0 < (etaA z).re := by
  rw [etaA,show (2*π:ℂ)=↑(2*π:ℝ) by push_cast; rfl,
    show (3:ℂ)=↑(3:ℝ) by push_cast; rfl,mul_re,ofReal_im,zero_mul,sub_zero,ofReal_re,div_ofReal_re]
  positivity

theorem etaA_half {z : ℂ} (hz : 0<z.re) :
    etaA z ^ (1/2:ℂ) = (Real.sqrt 3:ℂ) * (z/(2*π))^(1/2:ℂ) := by
  have hp : (π:ℂ)≠0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  have h0 : z/(2*π)≠0 := div_ne_zero (eta_pos_ne hz) (mul_ne_zero two_ne_zero hp)
  have hp3 : (3:ℂ) ^ (1/2:ℂ) = ↑(Real.sqrt 3) := by
    rw [Real.sqrt_eq_rpow,Complex.ofReal_cpow (by norm_num : (0:ℝ)≤3)]
    push_cast
    rfl
  rw [← hp3,etaA,show (3:ℂ)=↑(3:ℝ) by push_cast; rfl,
    cpow_def_of_ne_zero (mul_ne_zero (by norm_num) h0),
    log_ofReal_mul (by norm_num) h0, ofReal_log (by norm_num),
    add_mul,Complex.exp_add,← cpow_def_of_ne_zero (by norm_num : ((3:ℝ):ℂ)≠0),
    ← cpow_def_of_ne_zero h0]

theorem eta_input (z : ℂ) (j : ℤ) :
    etaTerm z j = cexp (-z/24) * cexp (-π * etaA z * j^2 + 2*π * etaB z * j) := by
  rw [etaTerm,etaA,etaB,← Complex.exp_add]
  congr 1
  have hp : (π:ℂ)≠0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  have h1 : -↑π*(3*(z/(2*π)))=-(3*z/2) := by
    rw [←mul_div_assoc,←mul_div_assoc,div_eq_iff (mul_ne_zero two_ne_zero hp)]
    ring
  have h2 : 2*↑π*(z/(4*π)+I/2)=z/2+↑π*I := by
    rw [mul_add,←mul_div_assoc,show 2*↑π*z/(4*π)=z/2 by
      rw [div_eq_iff (mul_ne_zero (by norm_num) hp)]; ring]
    ring
  rw [h1,h2]
  ring

theorem eta_output {z : ℂ} (hz : 0<z.re) (j : ℤ) :
    cexp (-z/24) * cexp (-π / etaA z * (j+I*etaB z)^2) =
      etaTwist (4*π^2/z) j := by
  rw [etaTwist,etaA,etaB,← Complex.exp_add]
  congr 1
  have hp : (π:ℂ)≠0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  have h0 := eta_pos_ne hz
  have he : -↑π/(3*(z/(2*π))) = -(4*↑π)^2/(24*z) := by
    rw [div_eq_div_iff (mul_ne_zero (by norm_num) (div_ne_zero h0 (mul_ne_zero two_ne_zero hp)))
      (mul_ne_zero (by norm_num) h0),←mul_div_assoc,←mul_div_assoc,
      eq_div_iff (mul_ne_zero two_ne_zero hp)]
    ring
  have hs : 4*↑π*((j:ℂ)+I*(z/(4*π)+I/2))=2*↑π*(2*j-1)+I*z := by
    rw [mul_add,mul_add,mul_add,mul_left_comm (4*(π:ℂ)) I (z/(4*π)),
      mul_div_cancel₀ _ (mul_ne_zero (by norm_num) hp),←mul_div_assoc I I (2:ℂ),←sq,I_sq]
    ring
  rw [he,div_mul_eq_mul_div,neg_mul,← mul_pow,hs]
  field_simp [h0]
  ring_nf
  simp only [I_sq]
  ring

/-- Poisson summation at the shifted Gaussian, then splitting the dual
sum by the residue modulo three. No choice of a square-root branch by
continuation is required on the open right half-plane. -/
theorem eta_series_inversion {z : ℂ} (hz : 0<z.re) :
    (z/(2*π))^(1/2:ℂ) * etaSeries z = etaSeries (4*π^2/z) := by
  have h : etaSeries z = 1/etaA z^(1/2:ℂ) * ∑' j : ℤ, etaTwist (4*π^2/z) j := by
    rw [etaSeries]
    simp_rw [eta_input,tsum_mul_left,Complex.tsum_exp_neg_quadratic (etaA_pos hz)]
    rw [mul_left_comm,← tsum_mul_left]
    simp_rw [eta_output hz]
  rw [h,etaTwist_sum (eta_reflect_pos hz),etaA_half hz]
  have hp : (π:ℂ)≠0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  have h0 : (z/(2*π))^(1/2:ℂ)≠0 := cpow_ne_zero_iff.mpr
    (Or.inl (div_ne_zero (eta_pos_ne hz) (mul_ne_zero two_ne_zero hp)))
  have h3 : (Real.sqrt 3:ℂ)≠0 := ofReal_ne_zero.mpr (by positivity)
  field_simp
  ring

end
end A002956.Circle
