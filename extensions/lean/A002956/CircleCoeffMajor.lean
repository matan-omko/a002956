import A002956.CircleModel
import A002956.CircleSaddle
import A002956.CircleProdBound
import A002956.EtaInversion
import A002956.CircleModelBound

namespace A002956.Circle
open Complex Finset
noncomputable section

variable {g m : ℕ} {t x θ : ℝ}

theorem saddle_exponent (h : Saddle g m t x) {w : ℂ} (hw : w ≠ 0) :
    (m:ℂ) * ((t:ℂ)*w) + (g:ℂ)*((Real.pi:ℂ)^2/(6*((t:ℂ)*w))-((t:ℂ)*w)/24) =
      (x:ℂ)/2*(w+w⁻¹) := by
  have hb : ((m:ℂ)-g/24)*t=(x:ℂ)/2 := by
    have hb := congrArg Complex.ofReal h.bal
    push_cast at hb
    exact hb
  have hc : (t:ℂ)*x = (Real.pi:ℂ)^2*g/3 := by
    have ht := h.tx
    unfold c at ht
    exact_mod_cast ht
  have ht : (t:ℂ)≠0 := ofReal_ne_zero.mpr h.tp.ne'
  have he : (g:ℂ)*((Real.pi:ℂ)^2/(6*((t:ℂ)*w))) = (x:ℂ)/2*w⁻¹ := by
    field_simp
    linear_combination -6 * w * hc
  rw [mul_sub,he,← hb]
  ring

theorem saddle_root (g : ℕ) (ht : 0<t) {w : ℂ} (hw : w≠0) :
    ((((t:ℂ)*w)/(2*Real.pi))^(1/2:ℂ))^g =
      (amp g t:ℂ) * Complex.exp ((g:ℂ)/2 * Complex.log w) := by
  have hp : 0<t/(2*Real.pi) := by positivity
  have he : ((t:ℂ)*w)/(2*Real.pi) = ((t/(2*Real.pi):ℝ):ℂ)*w := by push_cast; ring
  rw [he,Complex.cpow_def_of_ne_zero (mul_ne_zero (ofReal_ne_zero.mpr hp.ne') hw),
    Complex.log_ofReal_mul hp hw,← Complex.exp_nat_mul,amp,Real.rpow_def_of_pos hp,
    Complex.ofReal_exp,← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem saddle_transform (h : Saddle g m t x) (θ : ℝ) :
    integrand g m t θ = (amp g t:ℂ) * model g x (1+(θ/t:ℝ)*I) *
      P (4*Real.pi^2/((t:ℂ)+θ*I))^g := by
  let w : ℂ := 1+(θ/t:ℝ)*I
  have hw : w≠0 := by
    intro he
    have hh := congrArg re he
    simp [w] at hh
  have ht : (t:ℂ)≠0 := ofReal_ne_zero.mpr h.tp.ne'
  have he : (t:ℂ)+θ*I=(t:ℂ)*w := by
    unfold w
    push_cast
    field_simp
  have hz : 0<((t:ℂ)+θ*I).re := by simpa [mul_re] using h.tp
  rw [integrand,eta_inversion hz,mul_pow,mul_pow,←mul_assoc,he,saddle_root g h.tp hw,
    ←Complex.exp_nat_mul,model,Complex.exp_add]
  conv_rhs => rw [←saddle_exponent h hw,Complex.exp_add]
  unfold w
  ring

theorem reflected_re (ht : 0<t) (h0 : 0≤θ) (hθ : θ≤t) :
    1/t ≤ (4*Real.pi^2/((t:ℂ)+θ*I) : ℂ).re := by
  simp [div_re,mul_re,mul_im,pow_two,normSq_apply]
  have hd : 0<t*t+θ*θ := by positivity
  have hp : 2 ≤ 4*Real.pi*Real.pi := by nlinarith [Real.two_le_pi]
  rw [← one_div,div_le_div_iff₀ ht hd]
  nlinarith [mul_le_mul_of_nonneg_right hp (sq_nonneg t),sq_le_sq₀ h0 ht.le |>.mpr hθ]

theorem reflected_power (g : ℕ) {z : ℂ} (hz : 1≤z.re) :
    ‖P z ^ g - 1‖ ≤ ((g:ℝ)*3^g*5) * Real.exp (-z.re) := by
  have hp := P_infty hz
  have hk : ‖P z‖ ≤ 3 := by
    have hx := norm_add_le (P z-1) 1
    rw [sub_add_cancel,norm_one] at hx
    linarith [decay_ratio hz]
  rw [← geom_sum_mul,norm_mul]
  have hs : ‖∑ i ∈ range g, P z ^ i‖ ≤ (g:ℝ)*3^g := by
    apply (norm_sum_le _ _).trans
    apply (sum_le_sum (g:=fun _ => (3:ℝ)^g) ?_).trans
    · simp
    intro i hi
    rw [norm_pow]
    exact (pow_le_pow_left₀ (norm_nonneg _) hk i).trans
      (pow_le_pow_right₀ (by norm_num) (mem_range.mp hi).le)
  rw [mul_assoc ((g:ℝ)*3^g)]
  exact mul_le_mul hs hp (norm_nonneg _) (by positivity)

/-- On the central vertical segment the reflected Euler product contributes
only an exponentially small error, uniformly up to the endpoints. -/
theorem major_error (g : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ {m : ℕ} {t x θ : ℝ},
    Saddle g m t x → 0 ≤ θ → θ ≤ t →
    ‖integrand g m t θ - (amp g t : ℂ)*model g x (1+(θ/t:ℝ)*Complex.I)‖ ≤
      C * amp g t * Real.exp x * Real.exp (-1/t) := by
  refine ⟨(2:ℝ)^g * ((g:ℝ)*3^g*5),by positivity,?_⟩
  intro m t x θ h h0 hθ
  let z := (4*Real.pi^2/((t:ℂ)+θ*I) : ℂ)
  have hr : 1/t ≤ z.re := reflected_re h.tp h0 hθ
  have h1 : 1 ≤ z.re := ((le_div_iff₀ h.tp).mpr (by linarith [h.small])).trans hr
  have he : Real.exp (-z.re) ≤ Real.exp (-1/t) := by
    rw [Real.exp_le_exp,neg_div]
    exact neg_le_neg hr
  have hp : 0 ≤ amp g t := by unfold amp; have := h.tp; positivity
  have hy : θ/t ∈ Set.Icc (0:ℝ) 1 := ⟨div_nonneg h0 h.tp.le,(div_le_one h.tp).mpr hθ⟩
  rw [saddle_transform h θ,← mul_sub_one,norm_mul,norm_mul,Complex.norm_real,
    Real.norm_eq_abs,abs_of_nonneg hp]
  apply (mul_le_mul (mul_le_mul_of_nonneg_left (model_vertical (g:=g) h.xp.le hy) hp)
    ((reflected_power g h1).trans (mul_le_mul_of_nonneg_left he (by positivity)))
    (norm_nonneg _) (by positivity)).trans
  exact le_of_eq (by ring)

end
end A002956.Circle
