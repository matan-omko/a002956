import SharpSup

/-!
# A balanced integer divisor at every large order

Choose the divisor and the cofactor independently by flooring their
continuous optima. No prime gap estimate is needed. The map
V ↦ V²/(2 log V) expands ratios on [e,∞), so rounding the product
also gives the desired precision after inverting the scale.
-/

open Real Filter
open scoped Topology
noncomputable section
namespace A002956.PolarEnvelope
namespace Balanced

def U (v : ℝ) := v / (2*log v)
def V₀ (a : ℝ) (m : ℕ) := (m:ℝ)/a
def G (a : ℝ) (m : ℕ) := 2*a * U (V₀ a m)
def Q (a : ℝ) (m : ℕ) := U (V₀ a m) * (V₀ a m)^2 / (2*a)
def divisor (a : ℝ) (m : ℕ) := ⌊G a m⌋₊
def input (a : ℝ) (m : ℕ) := divisor a m * ⌊Q a m⌋₊

theorem dvd_input (a : ℝ) (m : ℕ) : divisor a m ∣ input a m := dvd_mul_right _ _

theorem U_pos {v : ℝ} (hv : 1 < v) : 0 < U v :=
  div_pos (by linarith) (mul_pos zero_lt_two (log_pos hv))

theorem U_infty : Tendsto U atTop atTop := by
  have h : Tendsto (fun x : ℝ => log x / x) atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero,?_⟩
    filter_upwards [eventually_gt_atTop 1] with x hx
    exact div_pos (log_pos hx) (by linarith)
  refine (h.inv_tendsto_nhdsGT_zero.atTop_div_const zero_lt_two).congr' ?_
  filter_upwards with x
  simp only [Pi.inv_apply, inv_div,U]
  ring

theorem U_mono {x y : ℝ} (hx : exp 1 ≤ x) (h : x ≤ y) : U x ≤ U y := by
  have he : 1 < exp 1 := by exact Real.one_lt_exp_iff.mpr zero_lt_one
  have hx' : 1 < x := he.trans_le hx
  have hy' : 1 < y := hx'.trans_le h
  have hx0 : 0 < x := by linarith
  have hy0 : 0 < y := by linarith
  have hl : 1 ≤ log x := by simpa using log_le_log (exp_pos 1) hx
  have hu := log_le_sub_one_of_pos (div_pos hy0 hx0)
  rw [log_div hy0.ne' hx0.ne'] at hu
  have hh : x * (log y - log x + 1) ≤ y := by
    rw [mul_comm,← le_div_iff₀ hx0]; linarith
  rw [U,U,div_le_div_iff₀ (mul_pos zero_lt_two (log_pos hx'))
    (mul_pos zero_lt_two (log_pos hy'))]
  nlinarith [mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr hl)]

/-- The inverse scale contracts relative errors. -/
theorem inverse_ratio {x y : ℝ} (hx : exp 1 ≤ x) (hy : exp 1 ≤ y)
    (h : U x * x ≤ U y * y) :
    (U x * x) / (U y * y) ≤ x/y ∧ x/y ≤ 1 := by
  have he : 1 < exp 1 := Real.one_lt_exp_iff.mpr zero_lt_one
  have hx0 : 0 < x := by linarith
  have hy0 : 0 < y := by linarith
  have hu := U_pos (he.trans_le hy)
  have hxy : x ≤ y := by
    by_contra! ht
    exact (not_lt_of_ge h) ((mul_lt_mul_of_pos_left ht hu).trans_le
      (mul_le_mul_of_nonneg_right (U_mono hy ht.le) hx0.le))
  refine ⟨?_,(div_le_one hy0).mpr hxy⟩
  rw [div_le_div_iff₀ (by positivity) hy0]
  nlinarith [mul_le_mul_of_nonneg_right (U_mono hx hxy) (mul_nonneg hx0.le hy0.le)]

variable {a : ℝ}

theorem V₀_infty (ha : 0 < a) : Tendsto (V₀ a) atTop atTop :=
  tendsto_natCast_atTop_atTop.atTop_div_const ha

theorem G_infty (ha : 0 < a) : Tendsto (G a) atTop atTop :=
  (U_infty.comp (V₀_infty ha)).const_mul_atTop (by positivity : 0 < 2*a)

theorem Q_infty (ha : 0 < a) : Tendsto (Q a) atTop atTop := by
  have h := V₀_infty ha
  have h2 : Tendsto (fun m => V₀ a m ^ 2) atTop atTop := by
    simpa only [sq] using h.atTop_mul_atTop₀ h
  exact ((U_infty.comp h).atTop_mul_atTop₀ h2).atTop_div_const (by positivity : 0 < 2*a)

theorem input_infty (ha : 0 < a) : Tendsto (input a) atTop atTop :=
  (tendsto_nat_floor_atTop.comp (G_infty ha)).atTop_mul_atTop₀
    (tendsto_nat_floor_atTop.comp (Q_infty ha))

theorem product (ha : 0 < a) (m : ℕ) :
    G a m * Q a m = (U (V₀ a m) * V₀ a m)^2 := by
  unfold G Q
  field_simp
  ring

theorem rounded_le (ha : 0 < a) : ∀ᶠ m in atTop,
    √(input a m : ℝ) ≤ U (V₀ a m) * V₀ a m := by
  filter_upwards [(V₀_infty ha).eventually (eventually_gt_atTop 1)] with m hm
  have hu := U_pos hm
  have hv : 0 < V₀ a m := by linarith
  have hg : 0 ≤ G a m := by unfold G; positivity
  have hq : 0 ≤ Q a m := by unfold Q; positivity
  apply sqrt_le_iff.mpr
  refine ⟨by positivity,?_⟩
  rw [← product ha,input,divisor,Nat.cast_mul]
  exact mul_le_mul (Nat.floor_le hg) (Nat.floor_le hq) (by positivity) hg

theorem rounded_ratio (ha : 0 < a) :
    Tendsto (fun m => √(input a m : ℝ) / (U (V₀ a m) * V₀ a m)) atTop (𝓝 1) := by
  have he := ((tendsto_nat_floor_div_atTop.comp (G_infty ha)).mul
    (tendsto_nat_floor_div_atTop.comp (Q_infty ha))).sqrt
  rw [one_mul, sqrt_one] at he
  refine he.congr' ?_
  filter_upwards [(V₀_infty ha).eventually (eventually_gt_atTop 1)] with m hm
  have hu := U_pos hm
  have hv : 0 < V₀ a m := by linarith
  simp only [Function.comp_apply,input,divisor,Nat.cast_mul]
  rw [div_mul_div_comm,product ha, sqrt_div (by positivity),sqrt_sq (by positivity)]

variable {V : ℕ → ℝ}

theorem inverse_limit (ha : 0 < a) (hv : Tendsto V atTop atTop)
    (hs : ∀ᶠ n in atTop, U (V n) * V n = √(n:ℝ)) :
    Tendsto (fun m => V (input a m) / V₀ a m) atTop (𝓝 1) := by
  have he : ∀ᶠ m in atTop, √(input a m : ℝ) / (U (V₀ a m) * V₀ a m) ≤
      V (input a m)/V₀ a m ∧ V (input a m)/V₀ a m ≤ 1 := by
    filter_upwards [(hv.comp (input_infty ha)).eventually (eventually_ge_atTop (exp 1)),
      (V₀_infty ha).eventually (eventually_ge_atTop (exp 1)),(input_infty ha).eventually hs,
      rounded_le ha] with m hm hm' h hs'
    rw [← h] at hs' ⊢
    exact inverse_ratio hm hm' hs'
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' (rounded_ratio ha) tendsto_const_nhds
    (he.mono fun _ h => h.1) (he.mono fun _ h => h.2)

theorem balanced_V (ha : 0 < a) (hv : Tendsto V atTop atTop)
    (hs : ∀ᶠ n in atTop, U (V n) * V n = √(n:ℝ)) :
    Tendsto (fun m => V (input a m) / (m:ℝ)) atTop (𝓝 (1/a)) := by
  have he := (inverse_limit ha hv hs).div_const a
  refine he.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with m hm
  rw [V₀]
  field_simp; ring

theorem balanced_divisor (ha : 0 < a) (hv : Tendsto V atTop atTop)
    (hs : ∀ᶠ n in atTop, U (V n) * V n = √(n:ℝ)) :
    Tendsto (fun m => (divisor a m:ℝ) / U (V (input a m))) atTop (𝓝 (2*a)) := by
  have he := (((tendsto_nat_floor_div_atTop.comp (G_infty ha)).mul
    (inverse_limit ha hv hs)).div (rounded_ratio ha) one_ne_zero).mul_const (2*a)
  rw [one_mul,div_one,one_mul] at he
  refine he.congr' ?_
  filter_upwards [(hv.comp (input_infty ha)).eventually (eventually_gt_atTop 1),
    (V₀_infty ha).eventually (eventually_gt_atTop 1),(input_infty ha).eventually hs]
    with m hm hm' h
  have hv' : 1 < V (input a m) := hm
  have hu := U_pos hv'
  have hu' := U_pos hm'
  have hx : 0 < V (input a m) := by linarith
  have hx' : 0 < V₀ a m := by linarith
  simp only [Function.comp_apply,divisor,Pi.div_apply]
  rw [← h,G]
  field_simp; ring

end Balanced
end A002956.PolarEnvelope
