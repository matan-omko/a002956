import UniformPolar

namespace A002956.Circle
open Elementary Real MeasureTheory
noncomputable section
variable {g m L : ℕ} {t x : ℝ}

theorem partitions_zero (g : ℕ) : partitions g 0 = 1 := by
  rw [← box_count g 0 0 0 le_rfl le_rfl, Nat.card_eq_fintype_card,Fintype.card_subtype]
  simp [Box,boxMass]

theorem polar_one (g : ℕ) (z : ℂ) : polarCut g 1 z = 1 := by
  simp [polarCut,partitions_zero]

private theorem polar_one_change (g : ℕ) (x : ℝ) (ht : 0 < t) :
    (∫ θ in (0:ℝ)..t, (polarModel g 1 t x θ).re) =
      amp g t*t*(∫ y in (0:ℝ)..1, (model g x (1+y*Complex.I)).re) := by
  let F (y : ℝ) := (model g x (1+y*Complex.I)).re
  have hu : (∫ θ in (0:ℝ)..t, amp g t * F (θ/t)) =
      amp g t * t * (∫ y in (0:ℝ)..1, F y) := by
    rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_comp_div F ht.ne',
      zero_div,div_self ht.ne',smul_eq_mul,mul_assoc]
  simpa only [polarModel,polar_one,mul_one,Complex.mul_re,Complex.ofReal_re,
    Complex.ofReal_im,zero_mul,sub_zero,F] using hu

def arcConstant (g : ℕ) := π * 6^g * Real.exp 1 + 2^g

theorem uniform_arc (h : Saddle g m t x) :
    |π * partitionPart g m - amp g t * t * arc g x| ≤
      arcConstant g * amp g t * Real.exp x * Real.exp (-(polarRate g 1*x)) := by
  have hm := uniform_polar h 1
  rw [polar_one_change g x h.tp,Nat.cast_one] at hm
  have ht := h.tp
  have ha : 0 ≤ amp g t := by unfold amp; positivity
  have hr : polarRate g 1 ≤ 1/4 := by
    apply (min_le_left _ _).trans
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith [Real.two_le_pi]
  have hr' : Real.exp (3*x/4) ≤ Real.exp (x-polarRate g 1*x) := by
    rw [Real.exp_le_exp]
    linarith [mul_le_mul_of_nonneg_right hr h.xp.le]
  have hi := mul_le_mul_of_nonneg_left ((contour_estimate (g:=g) h.xp.le).trans
    (mul_le_mul_of_nonneg_left hr' (by positivity)))
    (show 0 ≤ amp g t * t by positivity)
  rw [← abs_of_nonneg (show 0 ≤ amp g t*t by positivity),← abs_mul,mul_sub] at hi
  apply (abs_sub_le _ _ _).trans
  apply (add_le_add hm hi).trans
  rw [abs_of_nonneg (show 0 ≤ amp g t*t by positivity)]
  rw [show (1:ℝ)+x-polarRate g 1*x = 1+(x-polarRate g 1*x) by ring, Real.exp_add,
    sub_eq_add_neg,Real.exp_add]
  unfold arcConstant
  have hl := mul_le_of_le_one_right
    (show 0 ≤ amp g t * (2^g * (Real.exp x * Real.exp (-(polarRate g 1*x)))) by positivity)
    (show t ≤ 1 by linarith [h.small])
  linarith

/-- Finite-parameter form of saddle_exists. In the release, factor this
lemma out of that theorem and let the eventual wrapper apply it. -/
theorem finite_saddle (hg : 0 < g) (hm : g ≤ m) (hx : 2*c g ≤ X g m) :
    ∃ t, Saddle g m t (X g m) := by
  have hp : (0:ℝ)<g := by exact_mod_cast hg
  have hT : 0 < T g m := by unfold T; linarith [show (g:ℝ)≤m by exact_mod_cast hm]
  have xp : 0 < X g m := by unfold X; positivity
  let u := Real.sqrt ((g:ℝ)/T g m)
  let t := 2*π*u
  have hu : 0<u := by unfold u; positivity
  have tp : 0<t := by unfold t; positivity
  have hs : u^2 = (g:ℝ)/T g m := Real.sq_sqrt (by positivity)
  have he : X g m = π * (u*T g m)/6 := by
    unfold X
    rw [← Real.sqrt_sq (show 0≤u*T g m by positivity),mul_pow,hs]
    rw [show (g:ℝ)/T g m * T g m^2 = g*T g m by field_simp; ring]
  have tx : t * X g m = c g := by
    rw [he]
    unfold t c
    calc
      _ = π^2/3 * (u^2 * T g m) := by ring
      _ = _ := by rw [hs,div_mul_cancel₀ _ hT.ne']; ring
  refine ⟨t,hg,xp,tp,?_,rfl,tx,?_,?_⟩
  · apply le_of_mul_le_mul_right _ xp
    linarith
  · rw [he]
    unfold t T
    ring
  · have hu' : t/(2*π)=u := by unfold t; field_simp
    have hr : ((g:ℝ)/T g m)^A g=u*u^((g:ℝ)/2) := by
      rw [← hs,← Real.rpow_natCast_mul hu.le]
      rw [show (↑(2:ℕ):ℝ)*A g=1+(g:ℝ)/2 by unfold A; push_cast; ring,
        Real.rpow_add hu,Real.rpow_one]
    rw [Polar.scale,amp,hu',hr]
    unfold t
    ring

/-- Explicit principal-arc error in the normalization of Paper I. -/
theorem uniform_normalized_arc (hg : 0 < g) (hm : g ≤ m) (hx : 2*c g ≤ X g m) :
    |partitionPart g m / Polar.scale g m - CircleArc.normalized g (X g m)| ≤
      (2*arcConstant g/c g)*(X g m)^2*Real.exp (-(polarRate g 1*X g m)) := by
  obtain ⟨t,h⟩ := finite_saddle hg hm hx
  have hc : 1 ≤ X g m := by
    apply le_trans _ hx
    unfold c
    have hg' : 1 ≤ (g:ℝ) := by exact_mod_cast hg
    nlinarith [Real.two_le_pi, mul_le_mul_of_nonneg_left hg' (sq_nonneg π)]
  exact saddle_error h hc (by unfold arcConstant; positivity) (uniform_arc h)

end
end A002956.Circle
