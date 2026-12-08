import A002956.PowerCoefficients
import Mathlib.Analysis.Complex.CauchyIntegral

/-! A Cauchy estimate for the real restriction of a bounded holomorphic germ. -/

open scoped Real NNReal ENNReal

namespace A002956.Power.Gevrey

private theorem germCoeffBound {f : ℂ → ℂ} {R M : ℝ} (hr : 0 < R)
    (hb : ∀ z : ℂ, ‖z‖ ≤ R → ‖f z‖ ≤ M) (i : ℕ) :
    ‖cauchyPowerSeries f 0 R i‖ ≤ M * R⁻¹ ^ i := by
  have hi := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := 0) (b := 2 * π) (C := M) (f := fun θ => ‖f (circleMap 0 R θ)‖) (by
      intro θ _
      rw [Real.norm_of_nonneg (norm_nonneg _)]
      apply hb
      rw [norm_circleMap_zero, abs_of_pos hr])
  rw [sub_zero, abs_of_pos Real.two_pi_pos, Real.norm_eq_abs] at hi
  refine (norm_cauchyPowerSeries_le f 0 R i).trans ?_
  rw [abs_of_pos hr]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  rw [inv_mul_le_iff₀ Real.two_pi_pos, mul_comm (2 * π)]
  exact (le_abs_self _).trans hi

/-- The geometric tail on the half-radius disk. -/
theorem complexGermTail {f : ℂ → ℂ} {R M : ℝ} (hr : 0 < R) (hM : 0 ≤ M)
    (hf : DifferentiableOn ℂ f (Metric.closedBall 0 R))
    (hb : ∀ z : ℂ, ‖z‖ ≤ R → ‖f z‖ ≤ M) (d : ℕ) :
    ∃ a : ℕ → ℝ, (∀ i, |a i| ≤ M * R⁻¹ ^ i) ∧ ∀ x : ℝ, 0 ≤ x → 2*x ≤ R →
      |(f x).re - ∑ i ∈ Finset.range (d+1), a i * x^i| ≤ 2*M*(x/R)^(d+1) := by
  let p := cauchyPowerSeries f 0 R
  refine ⟨fun i => (p.coeff i).re, ?_, ?_⟩
  · intro i
    refine (Complex.abs_re_le_norm _).trans (((p i).le_opNorm (fun _ => (1:ℂ))).trans ?_)
    simpa using germCoeffBound hr hb i
  intro x hx hxr
  have hball : (x : ℂ) ∈ EMetric.ball 0 (ENNReal.ofNNReal ⟨R, hr.le⟩) := by
    rw [Metric.emetric_ball_nnreal, Metric.mem_ball, dist_zero_right, Complex.norm_real,
      Real.norm_of_nonneg hx]
    change x < R
    linarith
  have hs : HasSum (fun i => (p i fun _ => (x : ℂ)).re) (f x).re := by
    simpa only [zero_add] using Complex.hasSum_re
      ((hf.hasFPowerSeriesOnBall (R := ⟨R, hr.le⟩) hr).hasSum hball)
  have hq : 0 ≤ x / R := div_nonneg hx hr.le
  have hhalf : x / R ≤ 1 / 2 := (div_le_iff₀ hr).mpr (by linarith)
  have hg := (hasSum_geometric_of_lt_one hq (by linarith)).mul_left (M * (x/R)^(d+1))
  have ht := ((hasSum_nat_add_iff' (d+1)).mpr hs).norm_le_of_bounded hg (by
    intro i
    rw [Real.norm_eq_abs]
    refine (Complex.abs_re_le_norm _).trans (((p (i+(d+1))).le_opNorm _).trans ?_)
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, Complex.norm_real,
      Real.norm_of_nonneg hx]
    refine (mul_le_mul_of_nonneg_right (germCoeffBound hr hb _) (by positivity)).trans_eq ?_
    rw [div_eq_mul_inv, mul_pow, mul_pow, pow_add, pow_add]
    ring)
  simp only [Real.norm_eq_abs, FormalMultilinearSeries.apply_eq_pow_smul_coeff,
    smul_eq_mul, ← Complex.ofReal_pow, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero, mul_comm (x ^ _) _] at ht
  refine ht.trans ?_
  rw [mul_assoc 2, mul_comm 2]
  exact mul_le_mul_of_nonneg_left ((inv_le_iff_one_le_mul₀ (by linarith : 0 < 1-x/R)).mpr
    (by linarith)) (by positivity)

open Filter Asymptotics

/-- Identify the bounded analytic germ's coefficients with the unique arithmetic fit. -/
theorem fit_bound {a : ℕ → ℕ → ℝ} (ha : Local a) {g d : ℕ} (hg : 0<g)
    {f : ℂ → ℂ} {R M : ℝ} (hr : 0<R) (hM : 0≤M)
    (hf : DifferentiableOn ℂ f (Metric.closedBall 0 R))
    (hb : ∀ z : ℂ, ‖z‖ ≤ R → ‖f z‖ ≤ M)
    (he : (fun q : ℕ => localValue g d q - (f ((1/Real.sqrt q : ℝ) : ℂ)).re)
      =O[atTop] (fun q : ℕ => (1/Real.sqrt q)^(d+1))) :
    |a g d| ≤ M * R⁻¹ ^ d := by
  obtain ⟨b, hb', ht⟩ := complexGermTail hr hM hf hb d
  have hfit : Fit (fun q : ℕ => (f ((1/Real.sqrt q : ℝ) : ℂ)).re) b d := by
    refine isBigO_iff.mpr ⟨2*M / R^(d+1), ?_⟩
    filter_upwards [parameter_limit.eventually (eventually_lt_nhds (show 0<R/2 by linarith))]
      with q hq
    rw [Real.norm_eq_abs,Real.norm_of_nonneg (by positivity)]
    refine (ht _ (by positivity) (by linarith)).trans_eq ?_
    rw [div_pow]
    ring
  rw [((ha g hg d).transfer he).unique hfit le_rfl]
  exact hb' d

end A002956.Power.Gevrey
