import Application

/-! # Elementary normalization of the diagonal coefficient -/
namespace Minimax.A002956Result
open A002956 A002956.Power A002956.Elementary
noncomputable section

private theorem root {g : ℕ} (hg : 0 < g) :
    Real.sqrt (2 * Real.pi * H g) =
      Real.pi * (g:ℝ) ^ (1/4:ℝ) / Real.sqrt 3 := by
  have hp : 0 < (g:ℝ) := by exact_mod_cast hg
  unfold H
  rw [Real.sqrt_eq_iff_eq_sq (by positivity) (by positivity)]
  rw [div_pow, mul_pow, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3),
    ← Real.rpow_mul_natCast hp.le, show (1/4:ℝ)*(2:ℕ) = (1/2:ℝ) by norm_num,
    ← Real.sqrt_eq_rpow]
  ring

private theorem simplify_factor {g : ℕ} (hg : 0 < g) (t : ℝ) :
    factor g * (t / g * Leading.amplitude g) =
      (g:ℝ)^((g:ℝ)/2) * (24:ℝ)^(-colorOrder g) * t := by
  have hp : 0 < (g:ℝ) := by exact_mod_cast hg
  have he : (g:ℝ)^(colorOrder g+1) * (g:ℝ)^(A g) =
      (g:ℝ)^((g:ℝ)/2) * (g:ℝ)^(1/4:ℝ) * g := by
    rw [← Real.rpow_add hp, ← Real.rpow_add hp, ← Real.rpow_add_one hp.ne']
    congr 1
    unfold colorOrder A
    ring
  have hb : (1/24:ℝ)^B g = (24:ℝ)^(-colorOrder g) / 24 := by
    rw [B,Real.rpow_add (by norm_num : (0:ℝ) < 1/24),Real.rpow_one,one_div,
      Real.inv_rpow (by norm_num : (0:ℝ) ≤ 24), Real.rpow_neg (by norm_num : (0:ℝ) ≤ 24),
      div_eq_mul_inv]
  rw [factor,Leading.amplitude,lead,root hg,hb,Leading.K]
  have ht := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)
  field_simp
  linear_combination
    8 * Real.pi * t * (24:ℝ)^(-colorOrder g) * (g:ℝ)^(colorOrder g+1) * (g:ℝ)^(A g) * ht
      + 24 * Real.pi * t * (24:ℝ)^(-colorOrder g) * he

theorem diagonal_closed (i : ℕ) :
    diag i = ((i+1:ℕ):ℝ)^(((i+1:ℕ):ℝ)/2) * (24:ℝ)^(-colorOrder (i+1)) *
      (Nat.card {v : Counts (i+1) // ZeroFree v} : ℝ) := by
  rw [diag,local_rows.diagonal,Deep.constant_coeff (Nat.succ_pos i)]
  rw [Rat.cast_div, Rat.cast_natCast, Rat.cast_natCast]
  exact simplify_factor (Nat.succ_pos i) _

theorem sharp_closed {m : ℕ} (hm : 0 < m) :
    sharp m = (m:ℝ)^((m:ℝ)/2) * (24:ℝ)^(-colorOrder m) *
      (Nat.card {v : Counts m // ZeroFree v} : ℝ) *
      (1 / (m.totient : ℝ) - (if m.Prime then 0 else 1/(m:ℝ))) / 2 := by
  rw [sharp,diagonal_closed,Nat.sub_add_cancel hm]

end
end Minimax.A002956Result
