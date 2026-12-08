import A002956.CircleModelBound
import A002956.CircleMinor
import A002956.CircleSaddle

namespace A002956.Circle
open Real Set
noncomputable section

theorem integrand_minor {g m : ℕ} {t x θ : ℝ} (h : Saddle g m t x)
    (hl : t ≤ θ) (hu : θ ≤ π) :
    ‖integrand g m t θ‖ ≤ ‖integrand g m t 0‖ * Real.exp (-1/(105*t)) := by
  have ht := h.tp
  have ha : |θ| = θ := abs_of_nonneg (ht.le.trans hl)
  have hP := minor_arc_pow (θ:=θ) ht h.small (by rwa [ha]) (by rwa [ha]) g
  have hg : 1 ≤ (g:ℝ) := by exact_mod_cast h.gp
  have he : Real.exp (-(g:ℝ)/(105*t)) ≤ Real.exp (-1/(105*t)) :=
    Real.exp_monotone (div_le_div_of_nonneg_right (neg_le_neg hg) (by positivity))
  have e (z : ℝ) : ‖integrand g m t z‖ =
      Real.exp ((m:ℝ)*t) * ‖P ((t:ℂ)+z*Complex.I)^g‖ := by
    rw [integrand,norm_mul,Complex.norm_exp]
    simp [Complex.mul_re]
  rw [e,e]
  simp only [Complex.ofReal_zero,zero_mul,add_zero,norm_pow (P (t:ℂ)),mul_assoc]
  exact mul_le_mul_of_nonneg_left
    (hP.trans (mul_le_mul_of_nonneg_left he (by positivity))) (Real.exp_pos _).le

/-- Minor arc controlled by the approximation at the center and angular decay. -/
theorem minor_integral {g : ℕ} {C : ℝ} (hC : 0 ≤ C) {m : ℕ} {t x : ℝ}
    (h : Saddle g m t x)
    (h0 : ‖integrand g m t 0 - (amp g t : ℂ)*model g x (1+((0:ℝ)/t:ℝ)*Complex.I)‖ ≤
      C * amp g t * Real.exp x * Real.exp (-1/t)) :
    |∫ θ in t..Real.pi, (integrand g m t θ).re| ≤
      Real.pi * (C + 2^g) * amp g t * Real.exp x * Real.exp (-1/(105*t)) := by
  have ht := h.tp
  have hp : t ≤ π := h.small.trans (by linarith [Real.two_le_pi])
  have ham : 0 ≤ amp g t := by unfold amp; positivity
  have hm := model_vertical (g:=g) (y:=(0:ℝ)/t) h.xp.le (by simp)
  have h1 : ‖integrand g m t 0‖ ≤ (C+2^g)*amp g t*Real.exp x := by
    have he : Real.exp (-1/t) ≤ 1 := Real.exp_le_one_iff.mpr
      (div_nonpos_of_nonpos_of_nonneg (by norm_num) ht.le)
    have hc := h0.trans (mul_le_of_le_one_right (by positivity) he)
    have hb := mul_le_mul_of_nonneg_left hm ham
    have tri (a b : ℂ) : ‖a‖ ≤ ‖a-b‖+‖b‖ := by
      simpa only [sub_add_cancel] using norm_add_le (a-b) b
    calc
      _ ≤ _ := tri (integrand g m t 0)
        ((amp g t : ℂ)*model g x (1+((0:ℝ)/t:ℝ)*Complex.I))
      _ ≤ _ := by
        rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg ham]
        exact (add_le_add hc hb).trans_eq (by ring)
  let B := (C+2^g)*amp g t*Real.exp x*Real.exp (-1/(105*t))
  have hi (θ : ℝ) (hθ : θ ∈ Set.uIoc t π) : ‖(integrand g m t θ).re‖ ≤ B := by
    rw [Set.uIoc_of_le hp] at hθ
    rw [Real.norm_eq_abs]
    exact (Complex.abs_re_le_norm _).trans ((integrand_minor h hθ.1.le hθ.2).trans
      (mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le))
  rw [← Real.norm_eq_abs]
  apply (intervalIntegral.norm_integral_le_of_norm_le_const hi).trans
  rw [abs_of_nonneg (sub_nonneg.mpr hp)]
  exact (mul_le_mul_of_nonneg_left (sub_le_self π ht.le) (show 0 ≤ B by unfold B; positivity)).trans_eq
    (by unfold B; ring)

end
end A002956.Circle
