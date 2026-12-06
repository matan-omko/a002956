import A002956.QuantDefs
import A002956.QuantContour
import A002956.QuantGaussianUpper
import A002956.AllColorsTerms
import A002956.AllColorsTransfer

namespace A002956.Explicit
open Elementary Descent Real Finset
noncomputable section
variable {n g q m : ℕ}

def ArcEstimate : Prop :=
  ∀ (g : ℕ), 1 ≤ g → g ≤ 9 → ∀ x : ℝ, 0 < x →
    |CircleArc.normalized g x - Watson.series g (degree g) x| ≤ (10:ℝ)^22 / x^(degree g+1)

theorem normalized_bound (ha : ArcEstimate) (hg : 0 < g) (hi : g ≤ 9)
    (hx : (10:ℝ)^100 ≤ X g m) :
    |partitionPart g m / Polar.scale g m - Watson.series g (degree g) (X g m)| ≤
      10^23 / (X g m)^(degree g+1) := by
  have h1 : 1 ≤ X g m := by linarith
  have hp : 0 < X g m := by linarith
  refine (abs_sub_le _ (CircleArc.normalized g (X g m)) _).trans ?_
  have he := Circle.quant_estimate hg (by omega) hx
  have hs : degree g+1 ≤ 10 := by unfold degree; omega
  apply (add_le_add (he.trans (one_div_le_one_div_of_le (pow_pos hp _) (pow_le_pow_right₀ h1 hs)))
    (ha g hg hi _ hp)).trans
  rw [← add_div]
  exact div_le_div_of_nonneg_right (by norm_num) (by positivity)

theorem first_series (x : ℝ) : Watson.series 1 (degree 1) x = 1-1/x := by
  norm_num [Watson.series, degree, sum_range_succ, Watson.coefficient_formula,
    Elementary.term,prod_range_succ,Nat.factorial]
  ring

theorem lower_of_scale (ha : ArcEstimate) (hn : 0<n)
    (hx : (10:ℝ)^100 ≤ X 1 n) (hl : Z n ≤ 50 * (n:ℝ) * Polar.scale 1 n) : Lower n := by
  have h := normalized_bound ha (g:=1) (by decide) (by decide) hx
  rw [first_series] at h
  have hp := AllColors.scale_pos (g:=1) (by decide) hn
  have h1 : 1 ≤ X 1 n := by linarith
  have h2 : 1 / X 1 n ≤ 1/4 := by rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
  have h3 : (10:ℝ)^23 / X 1 n ^ (degree 1+1) ≤ 1/4 := by
    rw [div_le_div_iff₀ (pow_pos (by linarith : 0 < X 1 n) _) (by norm_num)]
    rw [one_mul]
    exact (show (10:ℝ)^23*4 ≤ X 1 n by linarith).trans (le_self_pow₀ h1 (Nat.succ_ne_zero (degree 1)))
  have hs : 1/2 ≤ partitionPart 1 n / Polar.scale 1 n := by linarith [(abs_le.mp h).1]
  rw [le_div_iff₀ hp] at hs
  unfold Lower
  nlinarith only [hl, mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg (α:=ℝ) n)]

theorem ample : (10:ℝ)^23 * exp (10^24) ≤ exp (10^25) := by
  rw [← le_div_iff₀ (exp_pos _), ← exp_sub]
  linarith [add_one_le_exp ((10:ℝ)^25-10^24)]

theorem partition_bound (hg : 0<g) (hi : g ≤ 41600000) (hgm : g≤m)
    (hx : (10:ℝ)^100 ≤ X g m)
    (hs : Polar.scale g m ≤ exp (10^24)*Z n / (q:ℝ)^(((g:ℝ)+3)/4)) :
    partitionPart g m ≤ exp (10^25)*Z n / (q:ℝ)^(((g:ℝ)+3)/4) := by
  have hp := AllColors.scale_pos hg hgm
  have he := Circle.quant_estimate hg hi hx
  have h1 : 1 ≤ X g m := by linarith
  have hu := CircleArc.quant_upper g (x:=X g m) (by linarith)
  have h2 := div_le_self (by norm_num : (0:ℝ)≤1) (one_le_pow₀ h1 (n:=10))
  have hh : partitionPart g m / Polar.scale g m ≤ 3 := by linarith [(abs_le.mp he).2]
  apply ((div_le_iff₀ hp).mp hh).trans
  apply (mul_le_mul_of_nonneg_left hs (by norm_num : (0:ℝ)≤3)).trans
  rw [←mul_div_assoc,←mul_assoc]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
    (le_trans (mul_le_mul_of_nonneg_right (by norm_num : (3:ℝ) ≤ 10^23) (exp_pos _).le) ample)
      (zpos _).le) (by positivity)
end
end A002956.Explicit
