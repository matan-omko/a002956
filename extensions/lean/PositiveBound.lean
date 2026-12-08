import PositiveBessel

/-! # Upper bounds by discrete convexity

The positive power series has a one-step doubling radius. Convexity
of each of its mixed differences turns this fact into a gain for every
clearing factor, without using derivatives.
-/
namespace A002956.PositiveStencil
noncomputable section

private theorem next_coeff {ν d : ℝ} (hv : 0 ≤ ν) (hd : 0 ≤ d) (k : ℕ) :
    ((k:ℝ)+1)^2 * coeff ν d (k+1) ≤ d * coeff ν d k := by
  have hr : 0 < rise ν k := lt_of_lt_of_le zero_lt_one (rise_one hv k)
  have hk : 0 < (k:ℝ) + 1 := by positivity
  have hν : 0 < ν + k + 1 := by positivity
  unfold coeff
  rw [rise, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, pow_succ d]
  rw [← mul_div_assoc, ← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
  linear_combination ((k:ℝ)+1)*d^k*d*(k.factorial:ℝ)*rise ν k * hv

private theorem pow_bound {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (k : ℕ) :
    y^(k+1) - x^(k+1) ≤ ((k:ℝ)+1) * (y-x) * y^k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h := mul_le_mul_of_nonneg_left ih hx
    have he : x * (((k:ℝ)+1) * (y-x) * y^k) ≤ y * (((k:ℝ)+1) * (y-x) * y^k) :=
      mul_le_mul_of_nonneg_right hxy (by have := sub_nonneg.mpr hxy; have := hx.trans hxy; positivity)
    push_cast
    linear_combination h + he

private theorem term_bound {ν d x y : ℝ} (hv : 0 ≤ ν) (hd : 0 ≤ d)
    (hx : 0 ≤ x) (hxy : x ≤ y) (hy : 0 < y) (hb : 4*d*(y-x)^2 ≤ y) (k : ℕ) :
    4*(coeff ν d (k+1)*y^(k+1) - coeff ν d (k+1)*x^(k+1)) ≤
      coeff ν d (k+1)*y^(k+1) + coeff ν d k*y^k := by
  have hp := coeff_nonneg hv hd (k+1)
  have hq := coeff_nonneg hv hd k
  have hi : 4*coeff ν d (k+1)*((k:ℝ)+1)*(y-x) ≤ coeff ν d (k+1)*y + coeff ν d k := by
    apply le_of_mul_le_mul_right _ hy
    linear_combination
      4*(y-x)^2 * next_coeff hv hd k +
      coeff ν d k * hb + coeff ν d (k+1) * sq_nonneg (2*((k:ℝ)+1)*(y-x)-y)
  have ht := mul_le_mul_of_nonneg_right hi (pow_nonneg hy.le k)
  have hs := mul_le_mul_of_nonneg_left (pow_bound hx hxy k) (show 0 ≤ 4*coeff ν d (k+1) by positivity)
  linear_combination ht + hs

theorem kernel_double {ν d x y : ℝ} (hv : 0 ≤ ν) (hd : 0 ≤ d)
    (hx : 0 ≤ x) (hxy : x ≤ y) (hb : 4*d*(y-x)^2 ≤ y) :
    kernel ν d y ≤ 2 * kernel ν d x := by
  rcases eq_or_lt_of_le (hx.trans hxy) with he|hy
  · have h0 := kernel_ge_one hv hd hx
    rw [show y=x by linarith]
    linarith
  let f (t : ℝ) (k : ℕ) := coeff ν d k*t^k
  have has (t : ℝ) (ht : 0 ≤ t) : HasSum (f t) (kernel ν d t) := (coeff_summable hv hd t ht).hasSum
  have shift (t : ℝ) (ht : 0 ≤ t) :
      HasSum (fun k => f t (k+1)) (kernel ν d t - 1) := by
    simpa [f,coeff,rise] using (hasSum_nat_add_iff' 1).mpr (has t ht)
  have h₁ := ((shift y hy.le).sub (shift x hx)).mul_left 4
  have h₂ := (shift y hy.le).add (has y hy.le)
  have hs := hasSum_le (fun k => term_bound hv hd hx hxy hy hb k) h₁ h₂
  linarith [kernel_ge_one hv hd hx]
end
end A002956.PositiveStencil
