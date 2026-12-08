import Mathlib

/-!
# Optimization of the first modular correction

The lemmas in this file concern the real-variable envelope after the analytic
estimate for an individual divisor. The contour argument is a separate proof.
Here A² = 24 κ, d = g / U, and V² = exp s with s = 2 log V.
-/

open Real Filter
open scoped Topology
noncomputable section
namespace A002956.PolarEnvelope

/-- Combining a Gaussian loss with an angularly varying modular loss. -/
theorem angular (a u : ℝ) :
    min 1 a ≤ (u ^ 2 + a) / (1 + u ^ 2) := by
  rw [le_div_iff₀ (by positivity : (0:ℝ) < 1 + u ^ 2), mul_add, mul_one]
  linarith [min_le_right (1:ℝ) a,
    mul_le_mul_of_nonneg_right (min_le_left (1:ℝ) a) (sq_nonneg u)]

def rate (A d : ℝ) := d/4 + A^2/d

/-- The quadratic loss when the divisor differs from the optimal scale. -/
theorem excess {d : ℝ} (A : ℝ) (hd : 0 < d) :
    rate A d = A + (d - 2*A)^2 / (4*d) := by
  unfold rate
  field_simp
  ring

theorem optimum {d : ℝ} (A : ℝ) (hd : 0 < d) :
    A ≤ rate A d ∧ (rate A d = A ↔ d = 2*A) := by
  rw [excess A hd]
  refine ⟨le_add_of_nonneg_right (by positivity), ?_⟩
  rw [add_eq_left, div_eq_zero_iff, or_iff_left (by positivity : 4*d ≠ 0)]
  simp [sub_eq_zero]

/-- Exact expression for the exponent on writing g = d U, R = U V. -/
theorem divisor_cost {U V d : ℝ} (A : ℝ) (hU : 0 < U) (hV : 0 < V) (hd : 0 < d)
    (h : 2 * log V * U = V) :
    (d*U)/2 * log (U*V / (d*U)) + A^2 * (U*V) / (d*U) =
    rate A d * V - (d/2)*log d * U := by
  rw [show U*V/(d*U) = V/d by field_simp; ring, log_div hV.ne' hd.ne',
    show A^2 * (U*V) / (d*U) = A^2/d*V by field_simp; ring]
  unfold rate
  linear_combination d/4 * h

/-- Scalar Laplace maximum, valid even for negative x. -/
theorem laplace {a : ℝ} (ha : 0 < a) (x : ℝ) :
    x * exp (-(a*x)) ≤ exp (-1) / a := by
  have h : a*x ≤ exp (a*x - 1) := by linarith [add_one_le_exp (a*x-1)]
  rw [le_div_iff₀ ha, show x * exp (-(a*x)) * a = a*x * exp (-(a*x)) by ring]
  refine (mul_le_mul_of_nonneg_right h (exp_pos _).le).trans_eq ?_
  rw [← exp_add]
  congr 1
  ring

/-- Square of the normalized m-th root of the model polar contribution. -/
def envelope (a m V : ℝ) : ℝ :=
  log m / (2 * log V) * (V/m * exp (-(a*(V/m))))^2

def typeSq (a : ℝ) := (exp (-1) / a)^2 / 2

/-- The sharp envelope bound is uniform over orders and all V > 1. -/
theorem envelope_le {a m V : ℝ} (ha : 0 < a) (hm : 0 < m) (hV : 1 < V) :
    envelope a m V ≤ typeSq a + exp (-1) / (4 * a * log V) := by
  have hv : 0 < V := by linarith
  have hlog := log_pos hV
  let x := V / m
  have hx : 0 < x := by unfold x; positivity
  have h1 : log m ≤ log V + 1/x := by
    have hh := log_le_sub_one_of_pos (div_pos hm hv)
    rw [log_div hm.ne' hv.ne'] at hh
    rw [show (1:ℝ)/x = m/V by unfold x; field_simp]
    linarith
  have h2 : (x * exp (-(a*x)))^2 ≤ (exp (-1)/a)^2 :=
    pow_le_pow_left₀ (by positivity) (laplace ha x) 2
  have h3 := laplace (show 0 < 2*a by positivity) x
  have hp : (x * exp (-(a*x)))^2 / x = x * exp (-(2*a*x)) := by
    rw [mul_pow, sq (exp _), ← exp_add, show -(a*x) + -(a*x) = -(2*a*x) by ring]
    field_simp; ring
  unfold envelope typeSq
  change log m / (2*log V) * (x * exp (-(a*x)))^2 ≤ _
  calc
    _ ≤ (log V + 1/x) / (2*log V) * (x * exp (-(a*x)))^2 := by
      gcongr
    _ = (x * exp (-(a*x)))^2 / 2 + (x * exp (-(2*a*x))) / (2*log V) := by
      rw [← hp]
      field_simp
      ring
    _ ≤ (exp (-1)/a)^2 / 2 + (exp (-1)/(2*a)) / (2*log V) := by gcongr
    _ = _ := by ring

/-- On every asymptotically optimal sequence the upper bound is attained.
The loss parameter can tend to a fixed positive constant from either side. -/
theorem attained {α : Type*} {F : Filter α} {a : ℝ} (ha : 0 < a)
    {B m V : α → ℝ} (hB : Tendsto B F (𝓝 a))
    (hm : Tendsto m F atTop) (hV : Tendsto V F atTop)
    (hx : Tendsto (fun i => V i / m i) F (𝓝 (1/a))) :
    Tendsto (fun i => envelope (B i) (m i) (V i)) F (𝓝 (typeSq a)) := by
  have hr := (hx.log (by positivity)).div_atTop (tendsto_log_atTop.comp hV)
  have he : Tendsto (fun i => log (m i) / (2 * log (V i))) F (𝓝 (1/2)) := by
    have hh := ((tendsto_const_nhds (x := (1:ℝ))).sub hr).div_const 2
    rw [sub_zero] at hh
    refine hh.congr' ?_
    filter_upwards [hm.eventually (eventually_gt_atTop 0),
      hV.eventually (eventually_gt_atTop 1)] with i hmi hvi
    have hlog := log_pos hvi
    simp only [Function.comp_apply, log_div (by linarith : V i ≠ 0) hmi.ne']
    field_simp
    ring_nf
    simp
  have ht := he.mul ((hx.mul (Real.continuous_exp.continuousAt.tendsto.comp
    (hB.mul hx).neg)).pow 2)
  rw [show a * (1/a) = 1 by field_simp,
    show (1:ℝ)/2 * (1/a * exp (-1))^2 = typeSq a by unfold typeSq; ring] at ht
  exact ht

end A002956.PolarEnvelope
