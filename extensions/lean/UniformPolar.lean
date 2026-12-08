import PolarCut

namespace A002956.Circle
open Complex MeasureTheory
noncomputable section
variable {g m L : ℕ} {t x θ : ℝ}

def polarRate (g L : ℕ) : ℝ := min (1/(35*Real.pi^2)) (12*L/g)

def polarModel (g L : ℕ) (t x θ : ℝ) : ℂ :=
  (amp g t:ℂ) * model g x (1+(θ/t:ℝ)*I) *
    polarCut g L (4*Real.pi^2/((t:ℂ)+θ*I))

private theorem reflected_exact (h : Saddle g m t x) (θ : ℝ) :
    (4*Real.pi^2/((t:ℂ)+θ*I):ℂ).re = 12*x/g/(1+(θ/t)^2) := by
  have ht := h.tp
  have hg : 0 < (g:ℝ) := by exact_mod_cast h.gp
  have htx := h.tx
  unfold c at htx
  calc
    _ = 4*Real.pi^2/t/(1+(θ/t)^2) := by
      rw [eq_div_iff (show 1+(θ/t)^2 ≠ 0 by positivity)]
      have hp : t*t+θ*θ ≠ 0 := by nlinarith [sq_pos_of_pos ht,sq_nonneg θ]
      simp [div_re,mul_re,mul_im,pow_two,normSq_apply]
      field_simp
      ring
    _ = _ := by
      congr 1
      field_simp
      linarith

private theorem polar_exponent (h : Saddle g m t x) (L : ℕ) (y : ℝ) :
    x/2*(1+1/(1+y^2)) + L*(1-12*x/g/(1+y^2)) ≤ L+x-polarRate g L*x := by
  have hg : 0 < (g:ℝ) := by exact_mod_cast h.gp
  have hr : polarRate g L ≤ 1/2 := by
    apply (min_le_left _ _).trans
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith [Real.two_le_pi]
  have hs : polarRate g L ≤ (y^2/2+12*L/g)/(1+y^2) := by
    rw [le_div_iff₀ (by positivity : 0 < 1+y^2)]
    linarith [mul_le_mul_of_nonneg_right hr (sq_nonneg y),
      show polarRate g L ≤ 12*L/g from min_le_right _ _]
  apply le_trans _ (sub_le_sub_left (mul_le_mul_of_nonneg_right hs h.xp.le) _)
  apply le_of_eq
  field_simp
  ring

theorem polar_major (h : Saddle g m t x) (L : ℕ) (h0 : 0 ≤ θ) (hθ : θ ≤ t) :
    ‖integrand g m t θ - polarModel g L t x θ‖ ≤
      amp g t * 6^g * Real.exp (L+x-polarRate g L*x) := by
  have ht := h.tp
  have ham : 0 ≤ amp g t := by unfold amp; positivity
  have hy := div_nonneg h0 ht.le
  have hy' := (div_le_one ht).mpr hθ
  have hz := (show 1 ≤ 1/t by rw [le_div_iff₀ ht]; linarith [h.small]).trans
    (reflected_re ht h0 hθ)
  have hm := model_bound (g:=g) (w:=1+(θ/t:ℝ)*I) (b:=1+1/(1+(θ/t)^2)) h.xp.le
    (by simp [mem_slitPlane_iff])
    ((norm_le_abs_re_add_abs_im _).trans (by simp [abs_of_nonneg hy]; linarith))
    (by simp [inv_re, normSq_apply,pow_two])
  rw [saddle_transform h,polarModel,← mul_sub,norm_mul,norm_mul,Complex.norm_real,
    Real.norm_eq_abs,abs_of_nonneg ham]
  refine (mul_le_mul (mul_le_mul_of_nonneg_left hm ham) (polar_tail g L hz)
    (norm_nonneg _) (by positivity)).trans ?_
  rw [reflected_exact h]
  apply le_trans _ (mul_le_mul_of_nonneg_left
    (Real.exp_monotone (polar_exponent h L (θ/t))) (by positivity))
  rw [Real.exp_add,show (6:ℝ) = 2*3 by norm_num,mul_pow]
  exact le_of_eq (by ring)

private theorem polar_center (h : Saddle g m t x) :
    ‖integrand g m t 0‖ ≤ amp g t * 6^g * Real.exp x := by
  have ht := h.tp
  have ham : 0 ≤ amp g t := by unfold amp; positivity
  have hz := (show 1 ≤ 1/t by rw [le_div_iff₀ ht]; linarith [h.small]).trans
    (reflected_re ht le_rfl ht.le)
  have hm := model_vertical (g:=g) (y:=(0:ℝ)/t) h.xp.le (by simp)
  rw [saddle_transform h,norm_mul,norm_mul,Complex.norm_real,
    Real.norm_eq_abs,abs_of_nonneg ham,norm_pow]
  apply (mul_le_mul (mul_le_mul_of_nonneg_left hm ham)
    (pow_le_pow_left₀ (norm_nonneg _) (P_bound_three hz) g)
    (by positivity) (by positivity)).trans
  rw [show (6:ℝ) = 2*3 by norm_num,mul_pow]
  exact le_of_eq (by ring)

theorem polar_minor (h : Saddle g m t x) (L : ℕ) (hl : t ≤ θ) (hu : θ ≤ Real.pi) :
    ‖integrand g m t θ‖ ≤ amp g t * 6^g * Real.exp (L+x-polarRate g L*x) := by
  have ht := h.tp
  have ham : 0 ≤ amp g t := by unfold amp; positivity
  have ha : |θ| = θ := abs_of_nonneg (ht.le.trans hl)
  have hP := minor_arc_pow (θ:=θ) ht h.small (by rwa [ha]) (by rwa [ha]) g
  have e (z : ℝ) : ‖integrand g m t z‖ =
      Real.exp ((m:ℝ)*t) * ‖P ((t:ℂ)+z*Complex.I)^g‖ := by
    rw [integrand,norm_mul,Complex.norm_exp]
    simp [Complex.mul_re]
  have hm : ‖integrand g m t θ‖ ≤ ‖integrand g m t 0‖ * Real.exp (-(g:ℝ)/(105*t)) := by
    rw [e,e]
    simp only [Complex.ofReal_zero,zero_mul,add_zero,norm_pow (P (t:ℂ)),mul_assoc]
    exact mul_le_mul_of_nonneg_left hP (Real.exp_pos _).le
  apply (hm.trans (mul_le_mul_of_nonneg_right (polar_center h) (Real.exp_pos _).le)).trans
  rw [mul_assoc,← Real.exp_add]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [Real.exp_le_exp]
  have he : -(g:ℝ)/(105*t) = -(1/(35*Real.pi^2))*x := by
    have htx := h.tx
    unfold c at htx
    field_simp
    linarith
  rw [he]
  linarith [mul_le_mul_of_nonneg_right (show polarRate g L ≤ 1/(35*Real.pi^2) from
    min_le_left _ _) h.xp.le, Nat.cast_nonneg (α:=ℝ) L]

private theorem polar_cont (g L : ℕ) (x : ℝ) (ht : 0<t) :
    Continuous (fun θ => (polarModel g L t x θ).re) := by
  let f (θ : ℝ) : ℂ := 1+(θ/t:ℝ)*I
  have hf : Continuous f := by unfold f; fun_prop
  have hm : Continuous (fun θ => model g x (f θ)) :=
    continuous_iff_continuousAt.mpr fun θ =>
      (model_cont (show f θ ∈ slitPlane by simp [f,mem_slitPlane_iff])).comp
        hf.continuousAt
  have hn (θ : ℝ) : (t:ℂ)+θ*I ≠ 0 := by
    intro hh
    have h := congrArg re hh
    simp at h
    exact ht.ne' h
  have hc : Continuous (polarCut g L) := by
    unfold polarCut
    apply continuous_finset_sum
    intro j _
    fun_prop
  exact continuous_re.comp ((continuous_const.mul hm).mul
    (hc.comp (continuous_const.div (by fun_prop) hn)))

/-- A uniform finite approximation to the *actual* g-coloured partition
coefficient. The integral retains exactly the first L dual Euler terms. -/
theorem uniform_polar (h : Saddle g m t x) (L : ℕ) :
    |Real.pi * partitionPart g m - (∫ θ in (0:ℝ)..t, (polarModel g L t x θ).re)| ≤
      Real.pi * (amp g t * 6^g * Real.exp (L+x-polarRate g L*x)) := by
  let C := amp g t * 6^g * Real.exp (L+x-polarRate g L*x)
  have ht := h.tp
  have hp : t ≤ Real.pi := h.small.trans (by linarith [Real.two_le_pi])
  have hc : Continuous (fun θ => (integrand g m t θ).re) :=
    Complex.continuous_re.comp (continuous_kernel g m ht)
  have hi := intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable 0 t (μ:=volume)) (hc.intervalIntegrable t Real.pi)
  have he : (∫ θ in (0:ℝ)..Real.pi, (integrand g m t θ).re) =
      Real.pi * partitionPart g m := coefficient_half g m ht
  have ha : |(∫ θ in (0:ℝ)..t, (integrand g m t θ).re) -
      (∫ θ in (0:ℝ)..t, (polarModel g L t x θ).re)| ≤ t*C := by
    rw [← intervalIntegral.integral_sub (hc.intervalIntegrable 0 t)
      ((polar_cont g L x ht).intervalIntegrable 0 t),← Real.norm_eq_abs]
    apply (intervalIntegral.norm_integral_le_of_norm_le_const (C:=C) ?_).trans
    · rw [sub_zero,abs_of_pos ht,mul_comm]
    intro θ hθ
    rw [Set.uIoc_of_le ht.le] at hθ
    rw [Real.norm_eq_abs,← Complex.sub_re]
    exact (abs_re_le_norm _).trans (polar_major h L hθ.1.le hθ.2)
  have hb : |∫ θ in t..Real.pi, (integrand g m t θ).re| ≤ (Real.pi-t)*C := by
    rw [← Real.norm_eq_abs]
    apply (intervalIntegral.norm_integral_le_of_norm_le_const (C:=C) ?_).trans
    · rw [abs_of_nonneg (sub_nonneg.mpr hp),mul_comm]
    intro θ hθ
    rw [Set.uIoc_of_le hp] at hθ
    rw [Real.norm_eq_abs]
    exact (abs_re_le_norm _).trans (polar_minor h L hθ.1.le hθ.2)
  rw [← he,← hi, add_sub_right_comm]
  exact ((abs_add_le _ _).trans (add_le_add ha hb)).trans_eq (by unfold C; ring)

end
end A002956.Circle
