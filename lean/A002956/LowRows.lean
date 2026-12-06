import A002956.LowScale
import A002956.LowRowsProfile
import A002956.LowRowsCompare
import A002956.QuantRowsSum

namespace A002956.Low
open Real Descent
noncomputable section

/-- The retained families at the smaller common threshold. Their three
profile losses and the change of formula all fit in the same budget. -/
theorem rows {n : ℕ} (h : (800:ℝ) ≤ log (n:ℝ)) :
    |Deep.localSum 9 n - E n| ≤ exp 110100 * remainderScale n ∧
    |Deep.localSum 9 n - F n| ≤ exp 110100 * remainderScale n := by
  have lo := lower_at (n:=n) (row_q h (one_mul n).symm (by decide))
  let B := exp 110100 * remainderScale n
  have hb : 0 ≤ B := by unfold B remainderScale scale rate; positivity
  have he : |Deep.localSum 9 n - E n| ≤ 81 * (3*(B/1000)) := by
    apply Explicit.sum_profiles (by positivity)
    intro g q b eq hg hi hdef
    apply profile_bound h lo eq hg hi hdef
    intro m hm hs
    have hq := row_q h eq (by omega)
    have hi' : (g:ℝ) ≤ 9 := by exact_mod_cast hi
    have hz := zpos n
    apply (uniform hq eq hg (by omega) hm hs).trans
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (exp_le_exp.mpr (by linarith)) hz.le) (by positivity)
  have hf : |E n - F n| ≤ B / 10 := by
    apply quant_compare h lo
    intro g q m eq hg hi hm hm'
    have hq := row_q h eq (by omega)
    apply short_error hq eq hg hi hm
    have hw : (m:ℝ)≤q+4 := by exact_mod_cast hm'
    have h1 : (1:ℝ)≤q := by exact_mod_cast (show 1≤q by omega)
    linarith [one_le_sqrt.mpr h1]
  change |Deep.localSum 9 n - E n| ≤ B ∧ |Deep.localSum 9 n - F n| ≤ B
  constructor
  · linarith only [he,hb]
  · linarith only [he,hf,hb,abs_sub_le (Deep.localSum 9 n) (E n) (F n)]

end
end A002956.Low
