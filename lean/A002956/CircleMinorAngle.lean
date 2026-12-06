import A002956.CircleMinorFactor

namespace A002956.Circle
noncomputable section

theorem angular_defect {t θ : ℝ} (ht : 0<t) (hl : t≤|θ|) (hu : |θ|≤Real.pi) :
    (1/8 : ℝ)*t^2 ≤ 1-Real.cos θ := by
  have h : (1/8 : ℝ) ≤ 2/Real.pi^2 := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith [Real.pi_le_four,Real.pi_pos]
  have hθ : t^2 ≤ θ^2 := (pow_le_pow_left₀ ht.le hl 2).trans_eq (sq_abs _)
  have hh := mul_le_mul h hθ (sq_nonneg _) (by positivity)
  linarith [Real.cos_le_one_sub_mul_cos_sq hu]

theorem angular_ratio {t θ : ℝ} (ht : 0<t) (hs : t≤1/2) (hl : t≤|θ|)
    (hu : |θ|≤Real.pi) {q : ℂ} (hr : ‖q‖=Real.exp (-t))
    (he : q.re=‖q‖*Real.cos θ) :
    (21/20 : ℝ)*(1-‖q‖) ≤ ‖1-q‖ := by
  have h1 : ‖q‖<1 := hr.trans_lt (Real.exp_lt_one_iff.mpr (by linarith))
  have h2 : 1/2≤‖q‖ := by linarith [Real.add_one_le_exp (-t)]
  have ht' : 1-‖q‖≤t := by linarith [Real.add_one_le_exp (-t)]
  have hd := angular_defect ht hl hu
  have hh := mul_le_mul h2 hd (by positivity) (norm_nonneg q)
  have hsq := pow_le_pow_left₀ (sub_nonneg.mpr h1.le) ht' 2
  have e := gap_sq q
  rw [he] at e
  by_contra! h
  nlinarith [sq_lt_sq' (show -((21/20:ℝ)*(1-‖q‖))< ‖1-q‖ by
    linarith [norm_nonneg (1-q)]) h]

theorem angular_exponent {t θ : ℝ} (ht : 0<t) (hs : t≤1/2) (hl : t≤|θ|)
    (hu : |θ|≤Real.pi) {q : ℂ} (hr : ‖q‖=Real.exp (-t))
    (he : q.re=‖q‖*Real.cos θ) :
    (-1/5 : ℝ)*((1-‖q‖)⁻¹-((1-q)⁻¹).re) ≤ -1/(105*t) := by
  have ha : 0<1-‖q‖ := sub_pos.mpr (hr.trans_lt (Real.exp_lt_one_iff.mpr (by linarith)))
  have hat : 1-‖q‖≤t := by linarith [Real.add_one_le_exp (-t)]
  have he' : ((1-q)⁻¹).re ≤ ((21/20 : ℝ)*(1-‖q‖))⁻¹ := by
    apply (Complex.re_le_norm _).trans
    rw [norm_inv]
    exact one_div_le_one_div_of_le (by positivity) (angular_ratio ht hs hl hu hr he)
      |>.trans_eq (by rw [one_div])
      |>.trans' (by rw [one_div])
  calc
    _ ≤ (-1/5 : ℝ)*((1-‖q‖)⁻¹-((21/20 : ℝ)*(1-‖q‖))⁻¹) := by linarith
    _ = -1/(105*(1-‖q‖)) := by field_simp; ring
    _ ≤ -1/(105*t) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      linarith

end
end A002956.Circle
