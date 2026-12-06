import A002956.EtaPoisson
import A002956.Pentagonal
import A002956.CircleProd

namespace A002956.Circle
open Complex Real Finset
noncomputable section

theorem eta_exponent (k : ℤ) :
    (((k*(3*k-1)/2).toNat:ℕ):ℂ) = (k:ℂ)*(3*k-1)/2 := by
  have hd : 2 ∣ k*(3*k-1) := by
    by_cases he : 2∣k
    · exact dvd_mul_of_dvd_left he _
    · exact dvd_mul_of_dvd_right (by omega) _
  have hp : 0≤k*(3*k-1) := by
    rcases le_or_gt k 0 with h|h
    · exact mul_nonneg_of_nonpos_of_nonpos h (by omega)
    · exact mul_nonneg h.le (by omega)
  rw [eq_div_iff (by norm_num : (2:ℂ)≠0)]
  have h : ((k*(3*k-1)/2).toNat:ℤ)*2=k*(3*k-1) := by
    rw [Int.toNat_of_nonneg (by omega),Int.ediv_mul_cancel hd]
  exact_mod_cast h

theorem eta_qterm (z : ℂ) (k : ℤ) :
    etaTerm z k = cexp (-z/24) * ((-1:ℂ)^k * cexp (-z)^((k*(3*k-1)/2).toNat)) := by
  rw [etaTerm,← Complex.exp_pi_mul_I,← Complex.exp_int_mul,← Complex.exp_nat_mul,
    ← Complex.exp_add,← Complex.exp_add,eta_exponent]
  congr 1
  ring

theorem eta_quotient {z : ℂ} (hz : 0<z.re) : etaSeries z = cexp (-z/24)/P z := by
  have hq : ‖cexp (-z)‖ < 1 := by
    rw [Complex.norm_exp,neg_re]
    exact Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hz)
  have hp : HasProd (fun j : ℕ => 1 - cexp (-((j:ℂ)+1) * z)) (cexp (logD z)) :=
    Complex.hasProd_of_hasSum_log (euler_ne hz) (summable_logD hz).hasSum
  have he (j : ℕ) : cexp (-((j:ℂ)+1)*z) = cexp (-z)^(j+1) := by
    rw [← Complex.exp_nat_mul,Nat.cast_add,Nat.cast_one,neg_mul,mul_neg]
  rw [etaSeries,P_eq_exp hz,div_eq_mul_inv,Complex.exp_neg (logD z),inv_inv,← hp.tprod_eq]
  simp_rw [eta_qterm,tsum_mul_left,he,pentagonal hq]

/-- Euler product inversion on the whole right half-plane. The power is
the principal complex square root, fixed by the Gaussian transform. -/
theorem eta_inversion {z : ℂ} (hz : 0<z.re) :
    P z = (z/(2*π))^(1/2:ℂ) * cexp (π^2/(6*z) - z/24) * P (4*π^2/z) := by
  have hw := eta_reflect_pos hz
  have he := eta_series_inversion hz
  rw [eta_quotient hz,eta_quotient hw,←mul_div_assoc,
    div_eq_div_iff (P_ne_zero hz) (P_ne_zero hw)] at he
  rw [show (π:ℂ)^2/(6*z)-z/24 = -z/24 - -(4*π^2/z)/24 by
    rw [div_mul_eq_div_div]; ring,Complex.exp_sub]
  apply mul_right_cancel₀ (Complex.exp_ne_zero (-(4*π^2/z)/24))
  rw [mul_right_comm (_ * (_ / _)),mul_assoc _ (_ / _),
    div_mul_cancel₀ _ (Complex.exp_ne_zero _),mul_comm (P z)]
  exact he.symm

end
end A002956.Circle
