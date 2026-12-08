import GammaCoeffs

/-! Mellin moments turn a uniform polynomial error on the positive
half-line into a uniform remainder for the normalized Bessel kernel. -/
open MeasureTheory Set Real Finset
noncomputable section
namespace A002956.PositiveStencil

private def moment (p : ℝ) (k : ℕ) (y : ℝ) : ℝ :=
  exp (-y) * y^(p+(k:ℝ))

private theorem moment_integrable {p : ℝ} (hp : 0 ≤ p) (k : ℕ) :
    Integrable (moment p k) (volume.restrict (Ioi 0)) := by
  have hx : 0 < p+1+(k:ℝ) := by positivity
  have he := GammaIntegral_convergent hx
  rw [show p+1+(k:ℝ)-1=p+k by ring] at he
  exact he

private theorem moment_integral {p : ℝ} (hp : 0 ≤ p) (k : ℕ) :
    (∫ y in Ioi 0, moment p k y) = Gamma (p+1+k) := by
  rw [Gamma_eq_integral (by positivity),show p+1+(k:ℝ)-1=p+k by ring]
  rfl

private theorem pointwise_transfer {p z B : ℝ} {L : ℕ} {a : ℕ → ℝ}
    (hz : 0 < z)
    (he : ∀ u : ℝ, 0 < u →
      |(if u < 1 then (1-u)^p else 0) - ∑ k ∈ range L, a k * u^k| ≤ B * (2*u)^L)
    {y : ℝ} (hy : 0 < y) :
    ‖(Ioo 0 (2*z)).indicator (gammaWeight p z) y -
      ∑ k ∈ range L, (a k / (2*z)^k) * moment p k y‖ ≤ B / z^L * moment p L y := by
  have h1 : (Ioo 0 (2*z)).indicator (gammaWeight p z) y =
      exp (-y)*y^p * (if y/(2*z) < 1 then (1-y/(2*z))^p else 0) := by
    simp [Set.indicator, hy, div_lt_iff₀ (show 0 < 2*z by positivity),gammaWeight,mul_ite]
  have h2 : (∑ k ∈ range L, (a k / (2*z)^k) * moment p k y) =
      exp (-y)*y^p * ∑ k ∈ range L, a k * (y/(2*z))^k := by
    rw [mul_sum]
    refine sum_congr rfl ?_
    intro k _
    rw [moment,Real.rpow_add_natCast hy.ne',div_pow]
    ring
  have h3 : B / z^L * moment p L y = exp (-y)*y^p * (B * (2*(y/(2*z)))^L) := by
    rw [moment,Real.rpow_add_natCast hy.ne',show 2*(y/(2*z))=y/z by field_simp; ring,div_pow]
    ring
  rw [h1,h2,h3,Real.norm_eq_abs,← mul_sub,abs_mul,
    abs_of_pos (show 0 < exp (-y)*y^p by positivity)]
  exact mul_le_mul_of_nonneg_left (he _ (by positivity)) (by positivity)

theorem gamma_transfer {p z B : ℝ} {L : ℕ} {a : ℕ → ℝ}
    (hp : 0 ≤ p) (hz : 0 < z)
    (he : ∀ u : ℝ, 0 < u →
      |(if u < 1 then (1-u)^p else 0) - ∑ k ∈ range L, a k * u^k| ≤ B * (2*u)^L) :
    |(∫ y in Ioo 0 (2*z), gammaWeight p z y) -
      ∑ k ∈ range L, a k / (2*z)^k * Gamma (p+1+k)| ≤ B / z^L * Gamma (p+1+L) := by
  let f := (Ioo 0 (2*z)).indicator (gammaWeight p z)
  let q (k : ℕ) := fun y => a k / (2*z)^k * moment p k y
  have hc : Continuous (gammaWeight p z) := by
    refine Continuous.mul (Continuous.mul (by fun_prop)
      (Continuous.rpow_const (by fun_prop) (fun _ => Or.inr hp))) ?_
    exact Continuous.rpow_const (by fun_prop) (fun _ => Or.inr hp)
  have hi : IntegrableOn (gammaWeight p z) (Ioo 0 (2*z)) :=
    hc.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have hf : Integrable f (volume.restrict (Ioi 0)) :=
    (hi.integrable_indicator measurableSet_Ioo).integrableOn
  have hq (k : ℕ) (_ : k ∈ range L) : Integrable (q k) (volume.restrict (Ioi 0)) :=
    (moment_integrable hp k).const_mul _
  have h := norm_integral_le_of_norm_le (f := fun y => f y - ∑ k ∈ range L, q k y)
    ((moment_integrable hp L).const_mul (B/z^L)) (by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
      exact pointwise_transfer hz he hy)
  rw [integral_sub hf (integrable_finset_sum _ hq),integral_finset_sum _ hq,
    integral_const_mul,moment_integral hp,Real.norm_eq_abs] at h
  dsimp only [f,q] at h
  rw [setIntegral_indicator measurableSet_Ioo,Set.inter_eq_right.mpr Set.Ioo_subset_Ioi_self] at h
  simpa only [integral_const_mul,moment_integral hp] using h

theorem normalizedI_expansion_of_taylor {ν d x z : ℝ} {L : ℕ}
    (hv : 1/2 ≤ ν) (hd : 0 ≤ d) (hx : 0 ≤ x) (hz : 0 < z) (hze : z^2=4*d*x)
    (he : ∀ u : ℝ, 0 < u →
      |(if u < 1 then (1-u)^(ν-1/2) else 0) - ∑ k ∈ range L, binCoeff (ν-1/2) k * u^k| ≤
      (1+exp (ν-1/2+L)) * (2*u)^L) :
    |normalizedI ν d x z - ∑ k ∈ range L, binCoeff (ν-1/2) k *
        (Gamma (ν+1/2+k)/Gamma (ν+1/2)) / (2*z)^k| ≤
      (1+exp (ν-1/2+L)) * (Gamma (ν+1/2+L)/Gamma (ν+1/2)) / z^L := by
  have h := gamma_transfer (sub_nonneg.mpr hv) hz he
  rw [show ν-1/2+1 = ν+1/2 by ring] at h
  have hg := Real.Gamma_pos_of_pos (show 0 < ν+1/2 by linarith)
  have ht := div_le_div_of_nonneg_right h hg.le
  rw [← abs_of_pos hg] at ht
  rw [← abs_div,abs_of_pos hg,sub_div,Finset.sum_div] at ht
  rw [normalizedI_gamma hv hd hx hz hze]
  convert ht using 1
  · congr 2
    apply sum_congr rfl
    intro k _
    ring
  · ring

end A002956.PositiveStencil
