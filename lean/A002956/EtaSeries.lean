import Mathlib.NumberTheory.ModularForms.JacobiTheta.TwoVariable

namespace A002956.Circle
open Complex Real Finset
noncomputable section

def etaTerm (z : ℂ) (j : ℤ) : ℂ :=
  cexp (π*I*j - z*(6*j-1)^2/24)

def etaSeries (z : ℂ) : ℂ := ∑' j : ℤ, etaTerm z j

def etaTwist (z : ℂ) (j : ℤ) : ℂ :=
  cexp (-π*I*(2*j-1)/6 - z*(2*j-1)^2/24)

theorem eta_pos_ne {z : ℂ} (hz : 0<z.re) : z≠0 := by
  intro h
  rw [h,zero_re] at hz
  exact lt_irrefl _ hz

theorem eta_reflect_pos {z : ℂ} (hz : 0<z.re) : 0<(4*π^2/z : ℂ).re := by
  have hp := normSq_pos.mpr (eta_pos_ne hz)
  rw [show (4*π^2:ℂ)=↑(4*π^2:ℝ) by push_cast; rfl,div_re,ofReal_re,ofReal_im,zero_mul,
    zero_div,add_zero]
  positivity

theorem eta_gaussian {a : ℂ} (ha : 0<a.re) (b c : ℂ) :
    Summable (fun j : ℤ => cexp (-a*j^2+b*j+c)) := by
  have hp : (π:ℂ)≠0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  have ht : 0<(a*I/π).im := by
    simp only [div_im,mul_I_im,ofReal_re,ofReal_im,mul_zero,zero_div,sub_zero]
    exact div_pos (mul_pos ha Real.pi_pos) (normSq_pos.mpr hp)
  have hs := (summable_jacobiTheta₂_term_iff (b/(2*π*I)) _).mpr ht
  refine (hs.mul_right (cexp c)).congr (fun j => ?_)
  rw [jacobiTheta₂_term,← Complex.exp_add]
  congr 1
  have hi : ↑π * I * (a*I/π) = -a := by
    rw [show ↑π * I * (a*I/π) = a * I^2 by field_simp only [hp]; ring]
    rw [I_sq,mul_neg_one]
  rw [show 2*↑π*I*j*(b/(2*↑π*I))=b*j by field_simp [I_ne_zero]; ring,
    mul_right_comm (↑π * I) ((j:ℂ)^2) _,hi,add_comm (b*(j:ℂ))]

theorem etaTwist_summable {z : ℂ} (hz : 0<z.re) : Summable (etaTwist z) := by
  have hp : 0<(z/6).re := by simpa using (div_pos hz (by norm_num : (0:ℝ)<6))
  refine (eta_gaussian hp (z/6-π*I/3) (π*I/6-z/24)).congr fun j => ?_
  rw [etaTwist]
  congr 1
  ring

theorem exp_period_int (z : ℂ) (k : ℤ) :
    cexp (z+k*(2*π*I)) = cexp z := by
  rw [Complex.exp_add,Complex.exp_int_mul,Complex.exp_two_pi_mul_I,one_zpow,mul_one]

theorem etaTwist_zero (z : ℂ) (k : ℤ) :
    etaTwist z (k*3) = cexp (π*I/6) * etaTerm z k := by
  rw [etaTwist,etaTerm,← Complex.exp_add,← exp_period_int _ k]
  push_cast
  congr 1
  ring

theorem etaTwist_one (z : ℂ) (k : ℤ) :
    etaTwist z (k*3+1) = cexp (-(π*I/6)) * etaTerm z (-k) := by
  rw [etaTwist,etaTerm,← Complex.exp_add]
  push_cast
  congr 1
  ring

theorem etaTwist_two (z : ℂ) (k : ℤ) :
    etaTwist z ((-1-k)*3+2) = -etaTwist z (k*3+2) := by
  rw [← neg_one_mul (etaTwist z _),← Complex.exp_pi_mul_I,etaTwist,etaTwist,← Complex.exp_add,
    ← exp_period_int (↑π*I+_) k]
  push_cast
  congr 1
  ring

theorem eta_phase : cexp (π*I/6) + cexp (-(π*I/6)) = (Real.sqrt 3:ℂ) := by
  have hc : Complex.cos ((π:ℂ)/6) = ↑(Real.sqrt 3)/2 := by
    have h := congrArg Complex.ofReal Real.cos_pi_div_six
    push_cast at h
    exact h
  rw [Complex.cos,neg_mul] at hc
  rw [show (π:ℂ)*I/6=↑π/6*I by ring]
  linear_combination 2 * hc

theorem etaTwist_third (z : ℂ) :
    (∑' k : ℤ, etaTwist z (k*3+2)) = 0 := by
  have he := (Equiv.subLeft (-1:ℤ)).tsum_eq (fun k => etaTwist z (k*3+2))
  change (∑' k : ℤ, etaTwist z ((-1-k)*3+2)) = _ at he
  simp_rw [etaTwist_two,tsum_neg] at he
  linear_combination -he/2

theorem etaTwist_sum {z : ℂ} (hz : 0<z.re) :
    (∑' j : ℤ, etaTwist z j) = (Real.sqrt 3:ℂ) * etaSeries z := by
  let e : Fin 3 × ℤ ≃ ℤ := (Equiv.prodComm _ _).trans (Int.divModEquiv 3).symm
  have hs := e.summable_iff.mpr (etaTwist_summable hz)
  rw [← e.tsum_eq (etaTwist z)]
  change (∑' p : Fin 3 × ℤ, (etaTwist z ∘ e) p) = _
  rw [hs.tsum_prod,tsum_fintype,Fin.sum_univ_three]
  change (∑' k : ℤ, etaTwist z (k*3+0)) + (∑' k : ℤ, etaTwist z (k*3+1)) +
    (∑' k : ℤ, etaTwist z (k*3+2)) = _
  simp_rw [etaTwist_third,add_zero,etaTwist_zero,etaTwist_one,tsum_mul_left]
  have hn : (∑' k : ℤ, etaTerm z (-k)) = etaSeries z := (Equiv.neg ℤ).tsum_eq (etaTerm z)
  rw [hn,← eta_phase,add_mul]
  rfl

end
end A002956.Circle
