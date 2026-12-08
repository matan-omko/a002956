import PositiveBessel

/-! # Beta moments for the positive saddle kernel -/
open MeasureTheory Set Real
noncomputable section
namespace A002956.PositiveStencil

theorem beta_real {u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
    (∫ t in Ioo (0:ℝ) 1, t^(u-1)*(1-t)^(v-1)) = Gamma u*Gamma v/Gamma (u+v) := by
  have h : 0 < Gamma (u+v) := Gamma_pos_of_pos (by positivity)
  rw [eq_div_iff h.ne',mul_comm _ (Gamma (u+v))]
  apply Complex.ofReal_injective
  have he := Complex.Gamma_mul_Gamma_eq_betaIntegral
    (s:=(u:ℂ)) (t:=(v:ℂ)) (by simpa using hu) (by simpa using hv)
  rw [← Complex.ofReal_add, Complex.Gamma_ofReal, Complex.Gamma_ofReal,
    Complex.Gamma_ofReal] at he
  rw [Complex.ofReal_mul, Complex.ofReal_mul, he, Complex.betaIntegral,
    intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 1),integral_Ioc_eq_integral_Ioo,
    ← integral_complex_ofReal]
  congr 1
  apply setIntegral_congr_fun measurableSet_Ioo
  intro t ht
  obtain ⟨hlo,hhi⟩ := ht
  simp only [Complex.ofReal_mul,Complex.ofReal_cpow hlo.le,
    Complex.ofReal_cpow (sub_nonneg.mpr hhi.le),Complex.ofReal_sub,Complex.ofReal_one]

private theorem square_image :
    (fun t : ℝ => t^2) '' Ioo (0:ℝ) 1 = Ioo (0:ℝ) 1 := by
  ext x
  constructor
  · rintro ⟨t,⟨ht,ht'⟩,rfl⟩
    exact ⟨by positivity,by dsimp; nlinarith⟩
  · rintro ⟨hx,hx'⟩
    refine ⟨√x,⟨sqrt_pos.mpr hx,?_⟩,sq_sqrt hx.le⟩
    rw [sqrt_lt hx.le (by norm_num)]
    linarith

theorem bessel_moment {ν : ℝ} (hv : 0 ≤ ν) (k : ℕ) :
    (∫ t in Ioo (0:ℝ) 1, t^(2*k)*(1-t^2)^(ν-1/2)) =
    Gamma ((k:ℝ)+1/2)*Gamma (ν+1/2)/(2*Gamma ((k:ℝ)+ν+1)) := by
  let f (u : ℝ) := u^((k:ℝ)+1/2-1)*(1-u)^(ν+1/2-1)
  have hf (x : ℝ) (_ : x ∈ Ioo (0:ℝ) 1) :
      HasDerivWithinAt (fun t => t^2) (2*x) (Ioo (0:ℝ) 1) x := by
    simpa using ((hasDerivAt_id' x).pow 2).hasDerivWithinAt (s := Ioo (0:ℝ) 1)
  have hi : InjOn (fun t : ℝ => t^2) (Ioo (0:ℝ) 1) := by
    intro x hx y hy he
    exact (sq_eq_sq₀ hx.1.le hy.1.le).mp he
  have hp := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo hf hi f
  rw [square_image] at hp
  have he : (∫ t in Ioo (0:ℝ) 1, f t) =
      2 * ∫ t in Ioo (0:ℝ) 1, t^(2*k)*(1-t^2)^(ν-1/2) := by
    rw [hp,← integral_const_mul]
    apply setIntegral_congr_fun measurableSet_Ioo
    intro x hx
    have hx' := hx.1
    have hpow : (x^2)^((k:ℝ)+1/2-1) = x^(2*k)/x := by
      rw [← rpow_natCast_mul hx'.le, show ((2:ℕ):ℝ)*((k:ℝ)+1/2-1) = ((2*k:ℕ):ℝ)-1 by
        push_cast; ring, rpow_sub hx',rpow_natCast,rpow_one]
    simp only [f,smul_eq_mul,abs_of_pos (show 0<2*x by positivity),hpow,
      show ν+1/2-1=ν-1/2 by ring]
    field_simp; ring
  unfold f at he
  rw [beta_real (by positivity) (by positivity),
    show (k:ℝ)+1/2+(ν+1/2)=(k:ℝ)+ν+1 by ring] at he
  rw [mul_comm (2:ℝ) (Gamma _),← div_div,he,mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0)]

end A002956.PositiveStencil
