import A002956.CircleEstimate

namespace A002956.Circle
open Real Elementary MeasureTheory
noncomputable section

/-- A concrete major-arc constant from the reflected product. -/
private def majorConst (g : ℕ) := (2:ℝ)^g * ((g:ℝ)*3^g*5)
private def totalConst (g : ℕ) := majorConst g + π * (majorConst g + 2^g) + 2^g
private def loss (g : ℕ) := min (1/4) (1/(105*c g))

private theorem central (g : ℕ) : ∀ {m : ℕ} {t x θ : ℝ},
    Saddle g m t x → 0 ≤ θ → θ ≤ t →
    ‖integrand g m t θ - (amp g t : ℂ)*model g x (1+(θ/t:ℝ)*Complex.I)‖ ≤
      majorConst g * amp g t * Real.exp x * Real.exp (-1/t) := by
  unfold majorConst
  intro m t x θ h h0 hθ
  let z := (4*Real.pi^2/((t:ℂ)+θ*Complex.I) : ℂ)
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


private theorem estimate {g m : ℕ} {t x : ℝ} (h : Saddle g m t x) :
    |π * partitionPart g m - amp g t * t * arc g x| ≤
      totalConst g * amp g t * Real.exp x * Real.exp (-(loss g*x)) := by
  have hC : 0 ≤ majorConst g := by unfold majorConst; positivity
  have hc : Continuous (fun θ => (integrand g m t θ).re) :=
    Complex.continuous_re.comp (continuous_kernel g m h.tp)
  have hi := intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable 0 t (μ:=volume)) (hc.intervalIntegrable t π)
  have hp : (∫ θ in (0:ℝ)..π, (integrand g m t θ).re) = π * partitionPart g m :=
    coefficient_half g m h.tp
  rw [← hp,← hi]
  exact combine hC h (major_integral hC h (fun _ h0 ht => central g h h0 ht))
    (minor_integral hC h (central g h le_rfl h.tp.le)) (contour_estimate h.xp.le)


private theorem saddle_at {g m : ℕ} (hg : 0<g) (hx : 2*c g ≤ X g m) :
    ∃ t, Saddle g m t (X g m) := by
  have hp : (0:ℝ)<g := by exact_mod_cast hg
  have xp : 0 < X g m := lt_of_lt_of_le (by unfold c; positivity) hx
  have hT : 0 < T g m := by
    by_contra! hh
    rw [X,Real.sqrt_eq_zero_of_nonpos (mul_nonpos_of_nonneg_of_nonpos hp.le hh)] at xp
    simp at xp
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


private theorem c_range {g : ℕ} (hg : 0 < g) (hG : g ≤ 41600000) :
    1 ≤ c g ∧ c g ≤ 10^9 := by
  have hlo : (1:ℝ) ≤ g := by exact_mod_cast hg
  have hhi : (g:ℝ) ≤ 41600000 := by exact_mod_cast hG
  unfold c
  constructor
  · have hu := mul_le_mul (pow_le_pow_left₀ (by norm_num) two_le_pi 2) hlo
      (by norm_num) (sq_nonneg π)
    linarith
  · have hu := mul_le_mul (pow_le_pow_left₀ pi_pos.le pi_le_four 2) hhi
      (by positivity) (by norm_num)
    linarith

private theorem major_le (g : ℕ) : majorConst g ≤ exp (4*(g:ℝ)+5) := by
  have h₂ : (2:ℝ)^g ≤ exp (g*1:ℝ) := by
    rw [exp_nat_mul]
    exact pow_le_pow_left₀ (by norm_num) (by linarith [add_one_le_exp 1]) _
  have h₃ : (3:ℝ)^g ≤ exp (g*2:ℝ) := by
    rw [exp_nat_mul]
    exact pow_le_pow_left₀ (by norm_num) (by linarith [add_one_le_exp 2]) _
  have hn : (g:ℝ) ≤ exp g := by linarith [add_one_le_exp (g:ℝ)]
  have hf : (5:ℝ) ≤ exp 5 := by linarith [add_one_le_exp 5]
  unfold majorConst
  refine (mul_le_mul h₂ (mul_le_mul (mul_le_mul hn h₃ (by positivity) (by positivity))
    hf (by norm_num) (by positivity)) (by positivity) (by positivity)).trans ?_
  rw [← exp_add,← exp_add,← exp_add]
  exact le_of_eq (by congr 1; ring)

private theorem prefactor {g : ℕ} (hg : 0 < g) (hG : g ≤ 41600000) :
    2 * totalConst g / c g ≤ exp (10^12) := by
  have hc := (c_range hg hG).1
  have hhi : (g:ℝ) ≤ 41600000 := by exact_mod_cast hG
  have h₂ : (2:ℝ)^g ≤ exp (4*(g:ℝ)+5) := by
    have ht : (2:ℝ)^g ≤ exp (g*1:ℝ) := by
      rw [exp_nat_mul]
      exact pow_le_pow_left₀ (by norm_num) (by linarith [add_one_le_exp 1]) _
    exact ht.trans (exp_le_exp.mpr (by linarith [(Nat.cast_nonneg (α:=ℝ) g)]))
  have hC : 0 ≤ majorConst g := by unfold majorConst; positivity
  apply le_trans (div_le_self (by unfold totalConst; positivity) hc)
  have hπ := mul_le_mul_of_nonneg_right pi_le_four (show 0 ≤ majorConst g + 2^g by positivity)
  calc
    _ ≤ 20 * exp (4*(g:ℝ)+5) := by unfold totalConst; linarith [major_le g]
    _ ≤ exp 20 * exp (4*(g:ℝ)+5) :=
      mul_le_mul_of_nonneg_right (by linarith [add_one_le_exp 20]) (exp_pos _).le
    _ ≤ _ := by rw [← exp_add,exp_le_exp]; linarith

private theorem decay {g : ℕ} {x : ℝ} (hg : 0 < g) (hG : g ≤ 41600000)
    (hx : (10:ℝ)^100 ≤ x) :
    (2*totalConst g/c g)*x^2*exp (-(loss g*x)) ≤ 1/x^10 := by
  have xp : 0 < x := by linarith
  have hc := c_range hg hG
  have hδ : 1/(10:ℝ)^12 ≤ loss g := by
    unfold loss
    refine le_min (by norm_num) ?_
    exact one_div_le_one_div_of_le (by linarith [hc.1]) (by linarith [hc.2])
  have hl : log x ≤ 2*√x := by
    have hu := log_le_sub_one_of_pos (sqrt_pos.mpr xp)
    rw [log_sqrt xp.le] at hu
    linarith
  have hr : (10:ℝ)^20 ≤ √x := by
    rw [le_sqrt (by positivity) xp.le]
    linarith
  have hb : (10:ℝ)^20 * √x ≤ x :=
    (mul_le_mul_of_nonneg_right hr (sqrt_nonneg x)).trans_eq (mul_self_sqrt xp.le)
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (prefactor hg hG)
    (sq_nonneg x)) (exp_pos _).le).trans ?_
  rw [le_div_iff₀ (by positivity)]
  rw [show x^2 = exp (↑(2:ℕ)*log x) by rw [exp_nat_mul,exp_log xp],
    show x^10 = exp (↑(10:ℕ)*log x) by rw [exp_nat_mul,exp_log xp],
    ← exp_add,← exp_add,← exp_add,exp_le_one_iff]
  push_cast
  linarith only [mul_le_mul_of_nonneg_right hδ xp.le,hr,hl,hb]

/-- The central arc approximation, with a uniform error for the full finite rectangle. -/
theorem quant_estimate {g m : ℕ} (hg : 0 < g) (hG : g ≤ 41600000)
    (hx : (10:ℝ)^100 ≤ X g m) :
    |partitionPart g m / Polar.scale g m - CircleArc.normalized g (X g m)| ≤
      1 / (X g m)^10 := by
  obtain ⟨t,h⟩ := saddle_at hg (m:=m) (by linarith [(c_range hg hG).2])
  exact (saddle_error h (by linarith) (by unfold totalConst majorConst; positivity)
    (estimate h)).trans (decay hg hG hx)

end
end A002956.Circle
