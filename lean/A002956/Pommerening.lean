import A002956.Unconditional

/-!
# Corollaries in the shifted convention

`a n` counts the atoms of the cyclic group of order `n` and includes the
singleton zero atom. `ell n = a n - 1` drops that atom. The results below are
consequences of `leading_equivalents`.
-/

namespace A002956.Pommerening
open Filter Topology Asymptotics

/-- The count `a n` without the singleton zero atom. -/
noncomputable def ell (n : ℕ) : ℕ := a n - 1

theorem ell_add_one {n : ℕ} (hn : 1 ≤ n) : ell n + 1 = a n :=
  Nat.sub_add_cancel (a_pos hn)

theorem ell_cast {n : ℕ} (hn : 1 ≤ n) : (ell n : ℝ) = (a n : ℝ) - 1 := by
  rw [← ell_add_one hn]; push_cast; ring

theorem ell_le (n : ℕ) : ell n ≤ a n := Nat.sub_le _ _

/-- If `f / g → 1` and `f ≥ 0`, then eventually `0 < g` and `f ≤ 2 g`. -/
theorem le_two_mul_of_ratio {f g : ℕ → ℝ} (hf : ∀ n, 0 ≤ f n)
    (h : Tendsto (fun n => f n / g n) atTop (𝓝 1)) :
    ∀ᶠ n in atTop, f n ≤ 2 * g n := by
  filter_upwards [h.eventually (eventually_lt_nhds (show (1:ℝ) < 2 by norm_num)),
    h.eventually (eventually_gt_nhds (show (0:ℝ) < 1 by norm_num))] with n h2 h0
  have hg : 0 < g n := by
    by_contra hg
    push_neg at hg
    have : f n / g n ≤ 0 := div_nonpos_of_nonneg_of_nonpos (hf n) hg
    linarith
  exact ((div_lt_iff₀ hg).mp h2).le

/-- `ell` is at most a constant times `n p(n)`. -/
theorem ell_isBigO :
    (fun n => (ell n : ℝ)) =O[atTop] (fun n : ℕ => (n:ℝ) * partitions 1 n) := by
  have h := le_two_mul_of_ratio (f := actual) (g := scale)
    (fun n => by unfold actual; positivity) leading_equivalents.2.1
  refine IsBigO.of_bound 2 ?_
  filter_upwards [h] with n hn
  have h1 : (ell n : ℝ) ≤ actual n := by unfold actual; exact_mod_cast ell_le n
  have h2 : scale n ≤ (n:ℝ) * partitions 1 n := by
    unfold scale
    have : (n.totient : ℝ) ≤ n := by exact_mod_cast Nat.totient_le n
    exact mul_le_mul_of_nonneg_right this (by positivity)
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
  linarith

/-- `ell` is at most a constant times `exp(π √(2n/3))`. -/
theorem ell_isBigO_exp :
    (fun n => (ell n : ℝ)) =O[atTop]
      (fun n : ℕ => Real.exp (Real.pi * Real.sqrt (2*(n:ℝ)/3))) := by
  have h := le_two_mul_of_ratio (f := fun n => (a n : ℝ)) (fun n => by positivity)
    leading_equivalents.2.2
  refine IsBigO.of_bound 1 ?_
  filter_upwards [h, eventually_ge_atTop 1] with n hn hn1
  set X := Real.exp (Real.pi * Real.sqrt (2*(n:ℝ)/3)) with hXdef
  have hX : 0 < X := Real.exp_pos _
  have h1 : (ell n : ℝ) ≤ a n := by exact_mod_cast ell_le n
  have ht : (n.totient : ℝ) ≤ n := by exact_mod_cast Nat.totient_le n
  have hnpos : (0:ℝ) < n := by exact_mod_cast hn1
  have hs : (1:ℝ) ≤ Real.sqrt 3 := by
    rw [show (1:ℝ) = Real.sqrt 1 by simp]
    exact Real.sqrt_le_sqrt (by norm_num)
  have h3 : (n.totient : ℝ) * X / (4 * Real.sqrt 3 * n) ≤ X / 4 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    have e1 : (n.totient : ℝ) * X ≤ n * X := mul_le_mul_of_nonneg_right ht hX.le
    have e2 : (n:ℝ) * X ≤ Real.sqrt 3 * n * X := by
      have := mul_le_mul_of_nonneg_right hs (by positivity : (0:ℝ) ≤ n * X)
      linarith
    nlinarith
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg hX.le]
  linarith

/-- Along powers of two, `ell (2^r) / (2^r p(2^r)) → 1/2`. -/
theorem ell_two_pow_ratio :
    Tendsto (fun r : ℕ => (ell (2^r) : ℝ) / ((2:ℝ)^r * partitions 1 (2^r)))
      atTop (𝓝 (1/2)) := by
  have hpow : Tendsto (fun r : ℕ => 2^r) atTop atTop :=
    Nat.tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  have hmain := leading_equivalents.2.1.comp hpow
  have hinv : Tendsto (fun r : ℕ => 1 / ((2:ℝ)^r * partitions 1 (2^r))) atTop (𝓝 0) := by
    have hg : Tendsto (fun r : ℕ => ((2:ℝ)^r)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp
        (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 2))
    refine squeeze_zero (fun r => by positivity) (fun r => ?_) hg
    rcases Nat.eq_zero_or_pos (partitions 1 (2^r)) with h | h
    · simp [h]
    · have hp : (1:ℝ) ≤ partitions 1 (2^r) := by exact_mod_cast h
      have h2 : (0:ℝ) < 2^r := by positivity
      rw [one_div]
      exact inv_anti₀ h2 (by nlinarith)
  have hlim : Tendsto (fun r : ℕ => 1/2 * (actual (2^r) / scale (2^r)) -
      1 / ((2:ℝ)^r * partitions 1 (2^r))) atTop (𝓝 (1/2 * 1 - 0)) :=
    (hmain.const_mul (1/2)).sub hinv
  rw [show (1/2 : ℝ) * 1 - 0 = 1/2 by norm_num] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with r hr
  have ht : ((2^r).totient : ℝ) = 2^(r-1) := by
    rw [Nat.totient_prime_pow Nat.prime_two hr]; simp
  have h2 : (2:ℝ)^r = 2 * 2^(r-1) := by
    rw [← pow_succ']; congr 1; omega
  rw [ell_cast Nat.one_le_two_pow]
  simp only [actual, scale, ht, h2]
  ring

end A002956.Pommerening
