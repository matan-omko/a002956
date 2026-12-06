import A002956.CircleSaddle
import A002956.CircleModelBound
import A002956.CircleProdKernel

namespace A002956.Circle
open Complex MeasureTheory
noncomputable section

theorem major_model_continuous (g : ℕ) (x : ℝ) :
    Continuous (fun y : ℝ => (model g x (1+y*Complex.I)).re) := by
  let f (y : ℝ) := 1+(y:ℂ)*I
  have hf : Continuous f := by unfold f; fun_prop
  have hs (y : ℝ) : f y ∈ slitPlane := by simp [f,mem_slitPlane_iff]
  have hl : Continuous (fun y => Complex.log (f y)) := continuous_iff_continuousAt.mpr
    (fun y => hf.continuousAt.clog (hs y))
  have hi := hf.inv₀ (fun y => slitPlane_ne_zero (hs y))
  exact continuous_re.comp (Continuous.cexp ((continuous_const.mul hl).add
    (continuous_const.mul (hf.add hi))))

theorem major_integral {g : ℕ} {C : ℝ} (hC : 0 ≤ C) {m : ℕ} {t x : ℝ}
    (h : Saddle g m t x)
    (he : ∀ θ : ℝ, 0 ≤ θ → θ ≤ t →
      ‖integrand g m t θ - (amp g t : ℂ)*model g x (1+(θ/t:ℝ)*Complex.I)‖ ≤
        C * amp g t * Real.exp x * Real.exp (-1/t)) :
    |(∫ θ in (0:ℝ)..t, (integrand g m t θ).re) -
      amp g t * t * (∫ y in (0:ℝ)..1, (model g x (1+y*Complex.I)).re)| ≤
      C * amp g t * Real.exp x * Real.exp (-1/t) := by
  let D := C * amp g t * Real.exp x * Real.exp (-1/t)
  let F (y : ℝ) := (model g x (1+y*Complex.I)).re
  have ht := h.tp
  have hd : 0≤D := by unfold D amp; positivity
  have hc : Continuous (integrand g m t) := continuous_kernel g m ht
  have hc' : Continuous (fun θ : ℝ => amp g t * F (θ/t)) :=
    continuous_const.mul ((major_model_continuous g x).comp (continuous_id.div_const t))
  have hu : amp g t * t * (∫ y in (0:ℝ)..1, F y) =
      ∫ θ in (0:ℝ)..t, amp g t * F (θ/t) := by
    rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_comp_div F ht.ne',
      zero_div,div_self ht.ne',smul_eq_mul,mul_assoc]
  rw [hu,← intervalIntegral.integral_sub (f:=fun θ => (integrand g m t θ).re) ((continuous_re.comp hc).intervalIntegrable 0 t)
    (hc'.intervalIntegrable 0 t),← Real.norm_eq_abs]
  apply (intervalIntegral.norm_integral_le_of_norm_le_const (C:=D) ?_).trans
  · rw [sub_zero,abs_of_pos ht]
    exact mul_le_of_le_one_right hd (by linarith [h.small])
  intro θ hθ
  rw [Set.uIoc_of_le ht.le] at hθ
  rw [Real.norm_eq_abs]
  have hb := (abs_re_le_norm _).trans (he θ hθ.1.le hθ.2)
  simpa only [Complex.sub_re,Complex.mul_re,Complex.ofReal_re,
    Complex.ofReal_im,zero_mul,sub_zero,F] using hb

end
end A002956.Circle
