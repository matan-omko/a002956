import A002956.SignCounting
import A002956.SignPrimes
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! # Density and asymptotic count of the positive moduli

The constant correction for the finitely many exceptional inputs is retained
until the last step. The prime squares give an asymptotic even for the excess
over the prime count itself.
-/

namespace A002956.Sign
open Filter Topology Asymptotics

private theorem real_prime_ratio :
    Tendsto (fun x : ℝ => (Nat.primeCounting ⌊x⌋₊ : ℝ) / (x / Real.log x)) atTop (𝓝 1) := by
  obtain ⟨c, hc, he⟩ := pi_alt
  have h : Tendsto (fun x : ℝ => 1 + c x) atTop (𝓝 1) := by
    simpa using ((isLittleO_one_iff ℝ).mp hc).const_add 1
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (1:ℝ)] with x hx
  have hl := Real.log_pos hx
  have hx0 : 0 < x := by linarith
  rw [he x, mul_div_assoc, mul_div_cancel_right₀ _ (div_pos hx0 hl).ne']

private theorem sqrt_atTop :
    Tendsto (fun n : ℕ => Real.sqrt n) atTop atTop := by
  simp_rw [Real.sqrt_eq_rpow]
  exact (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1 / 2)).comp tendsto_natCast_atTop_atTop

private theorem prime_ratio :
    Tendsto (fun n : ℕ => (Nat.primeCounting n : ℝ) / (n / Real.log n)) atTop (𝓝 1) := by
  simpa only [Function.comp_def, Nat.floor_natCast] using
    real_prime_ratio.comp (tendsto_natCast_atTop_atTop (R := ℝ))

/-- Prime squares account for an asymptotic excess of `2√n / log n`. -/
theorem count_excess {P : ℕ → Prop}
    (h : ∀ᶠ n in atTop, P n ↔ n.Prime ∨ primeSquare n) :
    Tendsto (fun n : ℕ => ((countUpTo P n : ℝ) - Nat.primeCounting n) /
      (2 * Real.sqrt n / Real.log n)) atTop (𝓝 1) := by
  obtain ⟨c, hc⟩ := count_eventually h
  have ha := real_prime_ratio.comp sqrt_atTop
  have hb := (x_log_x_atTop.comp sqrt_atTop).const_div_atTop (c:ℝ)
  have ht := ha.add hb
  rw [add_zero] at ht
  refine ht.congr' ?_
  filter_upwards [hc] with n hn
  have he : (countUpTo P n : ℝ) = (Nat.primeCounting n : ℝ) +
      Nat.primeCounting (Nat.sqrt n) + (c:ℝ) := by exact_mod_cast hn
  simp only [Function.comp_apply, Real.nat_floor_real_sqrt_eq_nat_sqrt,
    Real.log_sqrt (Nat.cast_nonneg n), he]
  rw [div_div_eq_mul_div (Real.sqrt n) (Real.log n) 2, mul_comm (Real.sqrt n) 2, ← add_div]
  ring

/-- The number of positive moduli is asymptotic to `n / log n`. -/
theorem count_pnt {P : ℕ → Prop}
    (h : ∀ᶠ n in atTop, P n ↔ n.Prime ∨ primeSquare n) :
    Tendsto (fun n : ℕ => (countUpTo P n : ℝ) / (n / Real.log n)) atTop (𝓝 1) := by
  have ht := prime_ratio.add ((count_excess h).mul (sqrt_atTop.const_div_atTop 2))
  rw [mul_zero, add_zero] at ht
  refine ht.congr' ?_
  filter_upwards [eventually_gt_atTop 1] with n hn
  have hn' : (1:ℝ) < n := by exact_mod_cast hn
  have hn0 : (0:ℝ) < n := by linarith
  have hl := Real.log_pos hn'
  have hs := Real.sqrt_pos.2 hn0
  field_simp
  ring_nf
  rw [Real.sq_sqrt hn0.le]
  ring

/-- Equivalently, the positive moduli and the primes have asymptotically equal counts. -/
theorem count_ratio {P : ℕ → Prop}
    (h : ∀ᶠ n in atTop, P n ↔ n.Prime ∨ primeSquare n) :
    Tendsto (fun n : ℕ => (countUpTo P n : ℝ) / Nat.primeCounting n) atTop (𝓝 1) := by
  have ht := (count_pnt h).div prime_ratio one_ne_zero
  rw [div_one] at ht
  refine ht.congr' ?_
  filter_upwards [eventually_gt_atTop 1] with n hn
  have hn' : (1:ℝ) < n := by exact_mod_cast hn
  have hd := div_pos (zero_lt_one.trans hn') (Real.log_pos hn')
  exact div_div_div_cancel_right₀ hd.ne' _ _

/-- The positive moduli have natural density zero. -/
theorem count_density {P : ℕ → Prop}
    (h : ∀ᶠ n in atTop, P n ↔ n.Prime ∨ primeSquare n) :
    Tendsto (fun n : ℕ => (countUpTo P n : ℝ) / n) atTop (𝓝 0) := by
  have ht := (count_pnt h).div_atTop
    (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ)))
  refine ht.congr' ?_
  filter_upwards [eventually_gt_atTop 1] with n hn
  have hn' : (1:ℝ) < n := by exact_mod_cast hn
  have hl := Real.log_pos hn'
  simp only [Function.comp_apply, div_div_eq_mul_div]
  field_simp
  ring

/-- The complement of a set of natural density zero has density one. -/
theorem count_compl_density {P : ℕ → Prop}
    (h : Tendsto (fun n : ℕ => (countUpTo P n : ℝ) / n) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ => (countUpTo (fun m => ¬P m) n : ℝ) / n) atTop (𝓝 1) := by
  classical
  have ht := h.const_sub 1
  rw [sub_zero] at ht
  refine ht.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hc : countUpTo P n + countUpTo (fun m => ¬P m) n = n := by
    unfold countUpTo
    refine (@Finset.filter_card_add_filter_neg_card_eq_card ℕ
      (Finset.Icc 1 n) P _ (fun m => Classical.propDecidable (¬ P m))).trans ?_
    simp
  have he : (countUpTo P n : ℝ) + countUpTo (fun m => ¬P m) n = n := by
    exact_mod_cast hc
  rw [sub_eq_iff_eq_add, ← add_div, add_comm, he, div_self (by positivity)]

end A002956.Sign
