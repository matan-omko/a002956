import A002956.CircleArcTaylor
import A002956.CircleArcGaussian

namespace A002956.CircleArc
open Real MeasureTheory
noncomputable section

def arg (x s : ℝ) := s^2/(2*x)
def body (g : ℕ) (x s : ℝ) := gauss s * amp g (arg x s)
def point (x θ : ℝ) := √(2*x)*sin (θ/2)
def speed (x θ : ℝ) := √(2*x)*cos (θ/2)/2

theorem body_continuous (g : ℕ) (x : ℝ) : Continuous (body g x) := by
  have hc : Continuous (arg x) := by unfold arg; fun_prop
  have hd : Continuous gauss := by unfold gauss; fun_prop
  exact hd.mul ((amp_continuous g).comp hc)

theorem point_deriv (x θ : ℝ) : HasDerivAt (point x) (speed x θ) θ := by
  have h := (((hasDerivAt_id' θ).div_const 2).sin.const_mul (√(2*x)))
  convert h using 1
  unfold speed
  ring

theorem point_end {x : ℝ} (hx : 0<x) : point x (π/2) = √x := by
  have he : point x (π/2)^2=x := by
    rw [point,mul_pow,sq_sqrt (by positivity),sin_sq_eq_half_sub,
      show 2*(π/2/2) = π/2 by ring,cos_pi_div_two]
    ring
  have hp : 0≤point x (π/2) := by
    rw [point,show π/2/2 = π/4 by ring,sin_pi_div_four]
    positivity
  rw [←Real.sqrt_sq hp,he]

theorem change_integrand (g : ℕ) {x θ : ℝ} (hx : 0<x)
    (hθ : θ ∈ Set.Icc 0 (π/2)) :
    body g x (point x θ) * speed x θ =
      √(2*π*x) * exp (-x) / π * (exp (x*cos θ)*cos (Polar.orderI g * θ)) := by
  have hc : 0≤cos θ := Real.cos_nonneg_of_mem_Icc ⟨by linarith [hθ.1,pi_pos],hθ.2⟩
  have ha : 0<cos (θ/2) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ.1,pi_pos],by linarith [hθ.2,pi_pos]⟩
  have hs : sin (θ/2)^2 = 1/2-cos θ/2 := by
    rw [sin_sq_eq_half_sub,mul_div_cancel₀ _ (by norm_num : (2:ℝ)≠0)]
  have hx' : 0<2*x := by positivity
  have hu : arg x (point x θ) = sin (θ/2)^2 := by
    rw [arg,point,mul_pow,sq_sqrt hx'.le,mul_div_cancel_left₀ _ hx'.ne']
  have hv : amp g (arg x (point x θ)) = cos (Polar.orderI g * θ) / cos (θ/2) := by
    rw [amp,hu,max_eq_left (by linarith : (1:ℝ)/2≤1-sin (θ/2)^2),
      show 1-sin (θ/2)^2=cos (θ/2)^2 by linarith [sin_sq_add_cos_sq (θ/2)],
      Real.sqrt_sq ha.le,ch_cos]
    push_cast
    rw [show ((g:ℝ)+2)*(θ/2)=Polar.orderI g*θ by unfold Polar.orderI; ring]
  have he : -(point x θ)^2 = -x+x*cos θ := by
    rw [point,mul_pow,sq_sqrt hx'.le,hs]
    ring
  have hr : √(2*π*x)/π=√(2*x)/√π := by
    rw [show 2*π*x=π*(2*x) by ring,Real.sqrt_mul pi_pos.le,
      div_eq_div_iff pi_pos.ne' (by positivity)]
    nlinarith [congrArg (fun p => p * √(2*x)) (sq_sqrt pi_pos.le)]
  rw [body,hv,gauss,he,exp_add,speed,mul_div_right_comm (√(2*π*x)) (exp (-x)),hr]
  field_simp
  ring

theorem substitution (g : ℕ) {x : ℝ} (hx : 0<x) :
    normalized g x = ∫ s in (0:ℝ)..√x, body g x s := by
  have hd : Continuous (speed x) := by unfold speed; fun_prop
  have h := intervalIntegral.integral_comp_mul_deriv
    (a:=0) (b:=π/2) (fun θ _ => point_deriv x θ) hd.continuousOn (body_continuous g x)
  rw [point_end hx,show point x 0=0 by simp [point]] at h
  rw [← h,normalized,←intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr (fun θ hθ => ?_)
  rw [Set.uIcc_of_le (by positivity : (0:ℝ)≤π/2)] at hθ
  exact (change_integrand g hx hθ).symm

end
end A002956.CircleArc
