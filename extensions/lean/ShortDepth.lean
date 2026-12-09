import ProfileRates

/-! # A sublinear number of extra coefficients suffices -/
namespace A002956.Joint
open Real Filter PolarEnvelope
open scoped Topology

noncomputable def shortDepth (s : ℕ) := ⌈(s:ℝ) / √(log (s:ℝ))⌉₊

private theorem sqrt_log_top :
    Tendsto (fun s : ℕ => √(log (s:ℝ))) atTop atTop := by
  simp only [sqrt_eq_rpow]
  exact (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/2)).comp
    (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)

theorem shortDepth_small :
    Tendsto (fun s : ℕ => (shortDepth s:ℝ)/(s:ℝ)) atTop (𝓝 0) := by
  have h := sqrt_log_top.inv_tendsto_atTop.add
    (tendsto_natCast_atTop_atTop (R:=ℝ)).inv_tendsto_atTop
  rw [add_zero] at h
  refine squeeze_zero' (Eventually.of_forall fun _ => by positivity) ?_ h
  filter_upwards [eventually_gt_atTop 0] with s hs
  have hs' : 0 < (s:ℝ) := by positivity
  calc
    _ ≤ ((s:ℝ) / √(log (s:ℝ)) + 1) / s :=
      div_le_div_of_nonneg_right (Nat.ceil_lt_add_one (by positivity)).le hs'.le
    _ = _ := by simp only [Pi.inv_apply, add_div, div_right_comm (s:ℝ) _ (s:ℝ),
      div_self hs'.ne', one_div]

/-- Any geometric factor is eventually smaller than the gain from the
extra powers of the scale at the first retained input. -/
theorem shortDepth_gain {B : ℝ} (hB : 0 < B) :
    ∀ᶠ s : ℕ in atTop, B^s ≤ (X s)^(shortDepth s) := by
  filter_upwards [eventually_gt_atTop 1,
    sqrt_log_top.eventually (eventually_ge_atTop (4*log B))] with s hs h
  have hs' : 1 < (s:ℝ) := by exact_mod_cast hs
  have hp := log_pos hs'
  have hx : 0 < X s := by unfold X; positivity
  rw [← log_le_log_iff (by positivity) (by positivity), log_pow, log_pow, X,
    log_sqrt (by positivity), log_sqrt (by positivity)]
  calc
    _ ≤ (s:ℝ) * (√(log (s:ℝ))/4) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ = ((s:ℝ)/√(log (s:ℝ))) * (log (s:ℝ)/2/2) := by
      field_simp
      linear_combination (4*(s:ℝ)) * sq_sqrt hp.le
    _ ≤ _ := mul_le_mul_of_nonneg_right (Nat.le_ceil _) (by positivity)

/-- The normalized error at order s+k for any k ≤ s. -/
theorem profile_extra {C D : ℝ} (hC : 0 ≤ C) (hD : 1 ≤ D) (hc : C * √2 ≤ D)
    {s k n : ℕ} (hs : 0 < s) (hk : k ≤ s) (hn : s^3 ≤ n) :
    (C * √(↑(s+k) : ℝ))^(s+k) / (X n)^k ≤
      ((48 * D^2)^s / (X s)^k) * ((1/48:ℝ)*√(s:ℝ))^s := by
  have hx : 0 < X s := by unfold X; positivity
  have hd : 0 < D := by linarith
  have harg : C * √(↑(s+k) : ℝ) ≤ D * √(s:ℝ) := by
    calc
      _ ≤ C * √(2*(s:ℝ)) := mul_le_mul_of_nonneg_left
        (sqrt_le_sqrt (by push_cast; linarith [show (k:ℝ) ≤ s by exact_mod_cast hk])) hC
      _ ≤ _ := by rw [sqrt_mul (by norm_num), ← mul_assoc]; gcongr
  refine (div_le_div₀ (by positivity) (pow_le_pow_left₀ (by positivity) harg (s+k))
    (by positivity) (pow_le_pow_left₀ (by positivity) (profile_scale hn) k)).trans ?_
  rw [mul_pow, mul_pow]
  refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ hD (show s+k ≤ 2*s by omega)) (by positivity)) (by positivity)).trans_eq ?_
  have h : 0 < √(s:ℝ) := by positivity
  rw [pow_add, pow_mul, mul_pow, mul_pow]
  field_simp
  ring

theorem profile_rate_short {C ε : ℝ} (hC : 0 ≤ C) (hε : 0 < ε) :
    ∀ᶠ s : ℕ in atTop, ∀ n : ℕ, s^3 ≤ n →
      (C * √(↑(s+shortDepth s) : ℝ))^(s+shortDepth s) / (X n)^(shortDepth s) ≤
        ε^s * ((1/48:ℝ)*√(s:ℝ))^s := by
  let D := max 1 (C * √2)
  have hd : 1 ≤ D := le_max_left _ _
  have hd' : 0 < D := lt_of_lt_of_le zero_lt_one hd
  filter_upwards [eventually_gt_atTop 0, shortDepth_small.eventually_lt_const zero_lt_one,
    shortDepth_gain (by positivity : 0 < 48 * D^2 / ε)] with s hs hk hg
  intro n hn
  have hks : shortDepth s ≤ s := by
    rw [div_lt_iff₀ (by positivity), one_mul] at hk
    exact_mod_cast hk.le
  refine (profile_extra hC hd (le_max_right _ _) hs hks hn).trans
    (mul_le_mul_of_nonneg_right ?_ (by positivity))
  rw [div_pow, div_le_iff₀ (by positivity)] at hg
  rwa [div_le_iff₀ (by unfold X; positivity), mul_comm (ε^s)]

end A002956.Joint
