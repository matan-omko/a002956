import PoissonWindow

/-! Two-sided bounds on the actual denominator-one Bessel kernel.
The product of two Poisson weights supplies the exponent, while
rounding the order introduces a loss of at most one logarithm. -/
namespace A002956.PositiveStencil
open Real Finset Filter
noncomputable section

theorem normalized_log_lower {ν d x y : ℝ} (hv : 1 ≤ ν) (hd : 0 ≤ d)
    (hx : 0 ≤ x) (hy : 1 ≤ y) (hs : y^2 = d*x) :
    2*y - ν * log y - (2+3*log y+(1+(ν+2)^2)/y) ≤
      log (kernel ν d x / Gamma (ν+1)) := by
  have yp := zero_lt_one.trans_le hy
  let k := ⌊y⌋₊
  let l := ⌈ν⌉₊
  have kl : (k:ℝ) ≤ y := Nat.floor_le yp.le
  have ku : y < (k:ℝ)+1 := Nat.lt_floor_add_one _
  have lu : (l:ℝ) < ν+1 := Nat.ceil_lt_add_one (by linarith)
  have a := normalized_hasSum hv hd hx hs
  have hsum : normalizedTerm ν y k ≤ kernel ν d x / Gamma (ν+1) :=
    (a.summable.le_tsum k (fun i _ => normalizedTerm_nonneg hv yp i)).trans_eq a.tsum_eq
  have hp1 := exponentialTerm_pos yp k
  have hp2 := exponentialTerm_pos yp (k+l)
  have hb : 0 < exponentialTerm y k * (exponentialTerm y (k+l) / y^l) := by positivity
  apply le_trans _ (Real.log_le_log hb ((normalizedTerm_ge hv yp k).trans hsum))
  rw [Real.log_mul hp1.ne' (by positivity), Real.log_div hp2.ne' (by positivity),
    Real.log_pow]
  have hkl : 0 ≤ (↑(k+l):ℝ)+1-y := by
    push_cast
    linarith [Nat.cast_nonneg (α:=ℝ) l]
  have H₁ : ((k:ℝ)+1-y)^2/y ≤ 1/y := by
    apply div_le_div_of_nonneg_right _ yp.le
    nlinarith
  have H₂ : ((↑(k+l):ℝ)+1-y)^2/y ≤ (ν+2)^2/y := by
    apply div_le_div_of_nonneg_right _ yp.le
    apply pow_le_pow_left₀ hkl
    push_cast
    linarith
  have H₃ := mul_le_mul_of_nonneg_right lu.le (Real.log_nonneg hy)
  rw [add_div]
  linarith [exponentialTerm_log_lower yp k, exponentialTerm_log_lower yp (k+l)]

theorem normalized_log_upper {ν d x y : ℝ} (hv : 1 ≤ ν) (hd : 0 ≤ d)
    (hx : 0 ≤ x) (hy : 1 ≤ y) (hs : y^2 = d*x) :
    log (kernel ν d x / Gamma (ν+1)) ≤ 2*y - ν * log y + log y := by
  have yp := zero_lt_one.trans_le hy
  have hh := normalized_hasSum hv hd hx hs
  have hi : kernel ν d x / Gamma (ν+1) ≤ exp y * (exp y / y^⌊ν⌋₊) := by
    apply le_of_tendsto' hh.tendsto_sum_nat
    intro m
    apply le_trans (sum_le_sum (s:=range m) (fun k _ => normalizedTerm_le hv yp k))
    rw [← sum_mul]
    exact mul_le_mul_of_nonneg_right (Real.sum_le_exp_of_nonneg yp.le _) (by positivity)
  have hp := lt_of_lt_of_le zero_lt_one (kernel_ge_one (by linarith : 0 ≤ ν) hd hx)
  have hG := Real.Gamma_pos_of_pos (show 0 < ν+1 by linarith)
  apply (Real.log_le_log (div_pos hp hG) hi).trans
  rw [Real.log_mul (by positivity) (by positivity), Real.log_div (by positivity)
    (by positivity), Real.log_pow, log_exp]
  linarith [mul_le_mul_of_nonneg_right (Nat.lt_floor_add_one ν).le (Real.log_nonneg hy)]

private theorem log_bessel {g j p : ℕ} {x : ℝ}
    (hj : 24*j < g) (hp : 0 < p) (hx : 0 < x) :
    log (bessel g j p x) = log (2*π*p) + order g * log (2*π*mass g j) +
     log (kernel (order g) (base g j) x / Gamma (order g+1)) := by
  have hm := mass_pos hj
  have hv : 0 < order g := by unfold order; positivity
  have hg := Real.Gamma_pos_of_pos (show 0 < order g+1 by positivity)
  have hk := lt_of_lt_of_le zero_lt_one (kernel_ge_one hv.le
    (show 0 ≤ base g j by unfold base; positivity) hx.le)
  unfold bessel scale
  rw [div_mul_eq_mul_div, mul_div_assoc, Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity), Real.log_rpow (by positivity)]

theorem bessel_lower {g j p : ℕ} {x y : ℝ}
    (hj : 24*j < g) (hp : 0 < p) (hx : 0 < x) (hy : 1 ≤ y) (hs : y^2 = base g j * x) :
    log (2*π*p) + order g * log (2*π*mass g j / y) + 2*y -
      (2+3*log y+(1+(order g+2)^2)/y) ≤ log (bessel g j p x) := by
  have hm := mass_pos hj
  have hv : 1 ≤ order g := by unfold order; simp; positivity
  have hd : 0 ≤ base g j := by unfold base; positivity
  rw [log_bessel hj hp hx, Real.log_div (by positivity) (by linarith)]
  linarith [normalized_log_lower hv hd hx.le hy hs]

theorem bessel_upper {g j p : ℕ} {x y : ℝ}
    (hj : 24*j < g) (hp : 0 < p) (hx : 0 < x) (hy : 1 ≤ y) (hs : y^2 = base g j * x) :
    log (bessel g j p x) ≤
      log (2*π*p) + order g * log (2*π*mass g j / y) + 2*y + log y := by
  have hm := mass_pos hj
  have hv : 1 ≤ order g := by unfold order; simp; positivity
  have hd : 0 ≤ base g j := by unfold base; positivity
  rw [log_bessel hj hp hx, Real.log_div (show 2*π*mass g j ≠ 0 by positivity) (by linarith)]
  linarith [normalized_log_upper hv hd hx.le hy hs]

end
end A002956.PositiveStencil
