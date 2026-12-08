import DivisorCost

/-! Sharp uniform optimization with the full logarithmic error of a row.
No differentiability argument or extremal divisor is required. -/
open Real Filter
noncomputable section
namespace A002956.ArithmeticLaw

theorem uniform_scale :
    ∀ᶠ V : ℝ in atTop, ∀ (U : ℝ) (n : ℕ),
      U*V = √(n:ℝ) → 2*log V*U = V →
      0 < U ∧ log V ≤ U ∧ log (n:ℝ) ≤ 4*U := by
  filter_upwards [eventually_gt_atTop 1, Real.tendsto_log_atTop.eventually (eventually_ge_atTop 12)]
    with V hv ht
  intro U n hr hu
  have hlog := Real.log_pos hv
  have ht' : 12 ≤ log V := ht
  have hv' : 0 < V := by linarith
  have h3 := Real.pow_div_factorial_le_exp _ hlog.le 3
  rw [Real.exp_log hv'] at h3
  norm_num [Nat.factorial] at h3
  have h : log V ≤ U := by
    apply le_of_mul_le_mul_left _ (show 0 < 2*log V by positivity)
    rw [hu]
    nlinarith [mul_le_mul_of_nonneg_right ht' (sq_nonneg (log V))]
  have hp := hlog.trans_le h
  have huv : U ≤ V := by nlinarith [mul_le_mul_of_nonneg_right ht' hp.le]
  refine ⟨hp,h,?_⟩
  have hl : log U ≤ log V := Real.log_le_log hp huv
  have hr' : log (n:ℝ)/2 = log U + log V := by
    rw [← Real.log_sqrt (by positivity), ← hr, Real.log_mul hp.ne' hv'.ne']
  linarith

private theorem log_const : 1 ≤ log (√24) := by
  apply (Real.le_log_iff_exp_le (by positivity)).mpr
  apply Real.le_sqrt_of_sq_le
  exact (pow_le_pow_left₀ (Real.exp_pos _).le Real.exp_one_lt_d9.le 2).trans (by norm_num)

private def base (K R y : ℝ) := y/2 * log (√24 * R/y) - K*y

private theorem log_room {K R g : ℝ} (hk : 0 < K) (hr : 0 < R) (hg : 0 < g)
    (he : 8*K ≤ log (R/g)) :
    1 + 2*K ≤ log (√24 * R/g) := by
  rw [mul_div_assoc, Real.log_mul (by positivity) (by positivity)]
  linarith [log_const]

/-- Tangent inequality for log, applied to the ratio of the two divisors. -/
private theorem base_mono {K R g y : ℝ} (hr : 0 < R) (hy : 0 < y) (h : y ≤ g)
    (he : 1 + 2*K ≤ log (√24 * R / g)) :
    base K R y ≤ base K R g := by
  have hg := hy.trans_le h
  have ht := Real.log_le_sub_one_of_pos (show 0 < g / y by positivity)
  have hb := mul_le_mul_of_nonneg_left ht hy.le
  rw [mul_sub, mul_div_cancel₀ _ hy.ne'] at hb
  have hlog : log (√24 * R/y) = log (√24 * R/g) + log (g/y) := by
    rw [← Real.log_mul (by positivity) (by positivity)]
    congr 1
    field_simp
  unfold base
  rw [hlog]
  linarith [mul_le_mul_of_nonneg_left he (sub_nonneg.mpr h)]

private def fee (K A : ℝ) := 4*A * (4*A+K)

private theorem base_bound {K A U V g : ℝ} (hk : 0 < K) (ha : 0 < A)
    (hu : 0 < U) (hv : 0 < V) (hg : 0 < g) (h : g ≤ 4*A*U) :
    g/2 * log V - fee K A * U ≤ base K (U*V) g := by
  have hlog : log (V/(4*A)) ≤ log (√24 * (U*V)/g) := by
    apply Real.log_le_log (by positivity)
    apply (div_le_div_iff₀ (by positivity) hg).mpr
    have h1 : (1:ℝ) ≤ √24 := Real.le_sqrt_of_sq_le (by norm_num)
    calc
      V*g ≤ V*(4*A*U) := mul_le_mul_of_nonneg_left h hv.le
      _ = 1*(U*V)*(4*A) := by ring
      _ ≤ _ := by gcongr
  rw [Real.log_div hv.ne' (by positivity)] at hlog
  have hlog' : log V - 4*A ≤ log (√24 * (U*V)/g) :=
    le_trans (by linarith [Real.log_le_sub_one_of_pos (show 0 < 4*A by positivity)]) hlog
  unfold fee base
  linarith [mul_le_mul_of_nonneg_left hlog' hg.le,
    mul_le_mul_of_nonneg_left h (show 0 ≤ 4*A + K by positivity), mul_pos ha hg]

private theorem amgm {A U V g : ℝ} (hu : 0 < U) (hv : 0 < V) (hg : 0 < g)
    (he : 2*log V*U = V) :
    A*V ≤ g/2 * log V + A^2 * (U*V)/g := by
  have h : log V = V / (2*U) := (eq_div_iff (by positivity)).mpr (by linarith)
  rw [h]
  field_simp
  rw [le_div_iff₀ (by positivity)]
  nlinarith [mul_nonneg (sq_nonneg (g-2*A*U)) hv.le]

private theorem pole_bound {K A R g : ℝ} (hr : 0 < R) (hg : 0 < g)
    (h : 4*K ≤ A^2 * g) (hk : 0 < K) :
    A^2 * R/(2*g) ≤ A^2 * R/g - K*(R/g^2) := by
  rw [show A^2 * R/g - K*(R/g^2) = (A^2*g-K)*R/g^2 by field_simp; ring,
      show A^2*R/(2*g) = (A^2*g/2)*R/g^2 by field_simp; ring]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) hr.le) (sq_nonneg _)

private theorem middle {K A U V g : ℝ} (hk : 0 < K) (ha : 0 < A)
    (hu : 0 < U) (_hv : 0 < V) (hg : 0 < g) (hl : A*U/2 ≤ g) (huv : V ≤ 2*U^2) :
    K*(U*V/g^2) ≤ 8*K/A^2*U := by
  have hg' := pow_le_pow_left₀ (show 0 ≤ A*U/2 by positivity) hl 2
  rw [show K*(U*V/g^2) = (K*U)*(V/g^2) by ring,
    show 8*K/A^2*U = (K*U)*(8/A^2) by ring]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  linarith [mul_le_mul_of_nonneg_right huv (sq_nonneg A)]

private theorem optimize {K A U V g : ℝ} (hk : 0 < K) (ha : 0 < A)
    (hu : 0 < U) (hv : 0 < V) (hg : 0 < g)
    (he : 2*log V*U = V) (hl : log V ≤ U)
    (h₁ : 4*K ≤ A^2*g) (h₂ : 8*K ≤ log (U*V/g)) :
    A*V - (fee K A + 8*K/A^2)*U ≤
      base K (U*V) g + (A^2*(U*V)/g - K*(U*V/g^2)) := by
  have hr := mul_pos hu hv
  have hb := log_room hk hr hg h₂
  have hp := pole_bound hr hg h₁ hk
  have hx : 0 < fee K A := by unfold fee; positivity
  have hy : 0 < 8*K/A^2 := by positivity
  rcases le_total g (A*U/2) with h|h
  · have hs : A*V ≤ A^2*(U*V)/(2*g) := by
      apply (le_div_iff₀ (by positivity)).mpr
      linarith [mul_le_mul_of_nonneg_left h (mul_pos ha hv).le]
    have hz : 0 ≤ base K (U*V) g := by
      unfold base
      linarith [mul_le_mul_of_nonneg_left hb hg.le]
    linarith [mul_pos (add_pos hx hy) hu]
  rcases le_total g (4*A*U) with h'|h'
  · have hvv : V ≤ 2 * U^2 := by nlinarith [mul_le_mul_of_nonneg_right hl hu.le]
    have hx₁ := base_bound hk ha hu hv hg h'
    have hx₂ := amgm (A:=A) hu hv hg he
    have hx₃ := middle hk ha hu hv hg h hvv
    linarith
  · have ht : 0 < 4*A*U := by positivity
    have hz := (base_bound hk ha hu hv ht le_rfl).trans (base_mono hr ht h' hb)
    have hn : 0 < A^2 * (U*V)/(2*g) := by positivity
    linarith [congrArg (fun x => A*x) he, mul_pos hy hu]

/-- The estimate is uniform over all divisors away from the two endpoints
by a fixed amount, even in the presence of the full row error. -/
theorem uniform_cost {K : ℝ} (hK : 0 < K) :
    ∃ L : ℝ, 0 < L ∧ ∀ᶠ V : ℝ in atTop, ∀ (U : ℝ) (n g : ℕ),
      U*V = √(n:ℝ) → 2*log V*U = V → 4*K ≤ pole*g → 8*K ≤ log (√(n:ℝ)/g) →
      √pole*V - L*U ≤ cost n g - K*((g:ℝ) + log (n:ℝ) + √(n:ℝ)/(g:ℝ)^2) := by
  have hp := pole_pos
  have ha : 0 < √pole := by positivity
  refine ⟨fee K (√pole) + 8*K/(√pole)^2 + 4*K, by unfold fee; positivity, ?_⟩
  filter_upwards [uniform_scale,eventually_gt_atTop 0] with V hs hv
  intro U n g hr he h₁ h₂
  have hg : 0 < (g:ℝ) := pos_of_mul_pos_right (by linarith : 0 < pole * g) hp.le
  obtain ⟨hu, hl, hn⟩ := hs U n hr he
  rw [← hr] at h₂
  have ht := optimize hK ha hu hv hg he hl (by rwa [Real.sq_sqrt hp.le]) h₂
  unfold base at ht
  rw [Real.sq_sqrt hp.le] at ht
  change _ ≤ ((g:ℝ)/2 * log (√24 * √(n:ℝ) / g) + pole * √(n:ℝ) / g) - _
  rw [← hr, Real.sq_sqrt hp.le]
  linarith [mul_le_mul_of_nonneg_left hn hK.le]

end A002956.ArithmeticLaw
