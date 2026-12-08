import A002956.ShearMoments

namespace A002956.Deep
open Finset

/-- The derivative of the integral generating series is divisible by the colour count. -/
theorem derivative_dvd {g : ℕ} (hg : 0 < g) (j : ℕ) :
    (g : ℤ) ∣ (j : ℤ) * PowerSeries.coeff ℤ j (defectSeries g) := by
  have e := PowerSeries.X_pow_dvd_iff.mp
    (defect_congr (d:=j) hg (Subset.refl _)) j (Nat.lt_succ_self j)
  rw [map_sub, sub_eq_zero,map_sum] at e
  rw [e,mul_sum]
  haveI : NeZero g := ⟨hg.ne'⟩
  exact dvd_sum fun b _ => Shear.stencil_dvd g b j

/-- Multiplication by the degree clears the denominator independently of the colour count. -/
theorem degree_integral {g : ℕ} (hg : 0 < g) (j : ℕ) :
    ∃ z : ℤ, (j : ℚ) * coeff g j = z := by
  obtain ⟨z,hz⟩ := derivative_dvd hg j
  refine ⟨z,mul_left_cancel₀ (by positivity : (g:ℚ) ≠ 0) ?_⟩
  rw [mul_left_comm,←defect_coeff hg j]
  exact_mod_cast hz

/-- The denominator divides the gcd of the row and degree. -/
theorem den_dvd_gcd (g j : ℕ) :
    (coeff g j).den ∣ Nat.gcd g j := by
  refine Nat.dvd_gcd (den_dvd g j) ?_
  by_cases hg : g = 0
  · simp [hg,coeff]
  by_cases hj : j = 0
  · simp [hj]
  obtain ⟨z,hz⟩ := degree_integral (Nat.pos_of_ne_zero hg) j
  have he := (eq_div_iff (by positivity : (j:ℚ) ≠ 0)).mpr ((mul_comm _ _).trans hz)
  rw [he]
  exact Int.natCast_dvd_natCast.mp (by
    simpa only [Rat.divInt_eq_div,Int.cast_natCast] using Rat.den_dvd z (j:ℤ))

theorem coeff_integral_of_coprime {g j : ℕ} (hc : Nat.Coprime g j) :
    ∃ z : ℤ, coeff g j = z := by
  have hd := den_dvd_gcd g j
  rw [hc.gcd_eq_one,Nat.dvd_one] at hd
  exact ⟨_,(Rat.coe_int_num_of_den_eq_one hd).symm⟩

end A002956.Deep
