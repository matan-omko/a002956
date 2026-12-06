import A002956.QuantBridge
import A002956.QuantScale
import A002956.QuantShift
import A002956.QuantGaussian

namespace A002956.Explicit
open Real Descent Elementary
noncomputable section
variable {n g q m : ℕ}

theorem arcEstimate : ArcEstimate := fun _ hg hG _ hx => CircleArc.quant_estimate hg hG rfl hx

theorem uniform (h : Range n) (g q : ℕ) (eq : n=g*q) (hg : 0<g) (hi : g≤41600000) :
    Envelope n g q := by
  intro m hm hs
  exact partition_bound hg hi ((large_q h eq hi).trans hm)
    ((sqrt_huge h).trans (x_lower h eq hg hi hm)) (scale_upper h eq hg hi hm hs)

theorem lower_from_arc (ha : ArcEstimate) (h : Range n) : Lower n := by
  have hn := h.huge.large.two
  have hx := x_lower (n:=n) (g:=1) (q:=n) (m:=n) h (one_mul n).symm
    (by decide) (by decide) le_rfl
  exact lower_of_scale ha (by omega) ((sqrt_huge h).trans hx) (scale_lower h)

private theorem combine_powers (hg : 0<g) (hi : g≤9) {x : ℝ} (hq : (1:ℝ) ≤ q)
    (hx : √q ≤ x) :
    (q:ℝ)^(13/4:ℝ) ≤ (q:ℝ)^(((g:ℝ)+3)/4) * x^(degree g+1) := by
  have qp : 0 < (q:ℝ) := by linarith
  apply le_trans _ (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (sqrt_nonneg _) hx (degree g+1))
    (rpow_nonneg (Nat.cast_nonneg q) (((g:ℝ)+3)/4)))
  rw [sqrt_eq_rpow,← rpow_mul_natCast qp.le, ← rpow_add qp]
  apply rpow_le_rpow_of_exponent_le hq
  have h : 10 ≤ g+2*(degree g+1) := by unfold degree; omega
  have h' : (10:ℝ) ≤ g+2*((degree g:ℝ)+1) := by exact_mod_cast h
  push_cast
  linarith

theorem short_error (ha : ArcEstimate) (h : Range n) (g q m : ℕ)
    (eq : n=g*q) (hg : 0<g) (hi : g≤9) (hm : q≤m) (hm' : m≤q+4) :
    |partitionPart g m - elementaryPart g m| ≤ exp (10^25)*Z n / (q:ℝ)^(13/4:ℝ) := by
  have big : g≤41600000 := by omega
  have gp := large_q h eq big
  have hq : (1:ℝ) ≤ q := by exact_mod_cast hg.trans_le gp
  have qp : 0 < (q:ℝ) := by linarith
  have hs : (m:ℝ) ≤ q+10^17*√q := by
    have hm4 : (m:ℝ)≤q+4 := by exact_mod_cast hm'
    linarith [one_le_sqrt.mpr hq]
  have hx := x_lower h eq hg big hm
  have hx' : √q ≤ X g m :=
    (sqrt_le_sqrt (Nat.cast_le.mpr (show q≤n by rw [eq]; exact Nat.le_mul_of_pos_left _ hg))).trans hx
  have xp : 0 < X g m := (sqrt_pos.mpr qp).trans_le hx'
  have sp := AllColors.scale_pos hg (gp.trans hm)
  have hz := zpos n
  have he := normalized_bound ha hg hi ((sqrt_huge h).trans hx)
  have hu := mul_le_mul he (scale_upper h eq hg big hm hs) sp.le (by positivity)
  rw [← abs_of_pos sp,← abs_mul, abs_of_pos sp, sub_mul,div_mul_cancel₀ _ sp.ne', mul_comm (Watson.series ..)] at hu
  rw [Polar.elementary_eq,← Watson.nine (show g ∈ rows from Finset.mem_Icc.mpr ⟨hg,hi⟩) _ xp]
  refine hu.trans ?_
  rw [div_mul_div_comm,← mul_assoc,mul_comm (X g m ^ _)]
  exact div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_right ample hz.le)
    (by positivity) (combine_powers hg hi hq hx')
end
end A002956.Explicit
