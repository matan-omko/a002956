import A002956.Asymptotic

namespace A002956.Low

/-- For a common positive denominator the two relative-error intervals can
intersect only when the estimates satisfy this strict separation bound. -/
theorem joint_gap {a u v t : ℝ} (ha : 0 < a) (ht : 1 ≤ t)
    (hu : |a - u| / a < 1 / t) (hv : |a - v| / a < 1 / t) :
    t * |u - v| < u + v := by
  have hp : 0 < t := by linarith
  have side {x y : ℝ} (hx : |a - x| / a < 1 / t)
      (hy : |a - y| / a < 1 / t) : t * (x - y) < x + y := by
    rw [div_lt_div_iff₀ ha hp, one_mul] at hx hy
    have h₁ : t * x < (t + 1) * a := by
      linarith only [hx,mul_le_mul_of_nonneg_right (neg_le_abs (a-x)) hp.le]
    have h₂ : (t - 1) * a < t * y := by
      linarith only [hy,mul_le_mul_of_nonneg_right (le_abs_self (a-y)) hp.le]
    have h₃ := mul_le_mul_of_nonneg_left h₁.le (sub_nonneg.mpr ht)
    have h₄ := mul_lt_mul_of_pos_left h₂ (by linarith : 0 < t + 1)
    apply lt_of_mul_lt_mul_left _ hp.le
    linarith only [h₃,h₄]
  rcases le_total v u with h|h
  · rw [abs_of_nonneg (sub_nonneg.mpr h)]
    exact side hu hv
  · rw [abs_of_nonpos (sub_nonpos.mpr h),neg_sub,add_comm u v]
    exact side hv hu

/-- A positive lower bound on the normalized discrepancy of E and F
can rule out simultaneous success, without evaluating the count. -/
theorem obstruction {n : ℕ} (hn : 0 < n)
    (hgap : E n + F n ≤ (n:ℝ)^2 * |E n - F n|) :
    1 / (n:ℝ)^2 ≤ max (|(a n:ℝ) - E n| / (a n:ℝ)) (|(a n:ℝ) - F n| / (a n:ℝ)) := by
  apply le_of_not_gt
  intro h
  obtain ⟨he,hf⟩ := max_lt_iff.mp h
  exact (not_lt.mpr hgap) (joint_gap (Nat.cast_pos.mpr (a_pos hn))
    (one_le_pow₀ (show (1:ℝ) ≤ n by exact_mod_cast hn)) he hf)

end A002956.Low
