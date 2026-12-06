import A002956.LowRowsBalance
import A002956.LowRowsNewton

namespace A002956.Low
open Real Descent DeepProfile Finset Balance
noncomputable section

private theorem combine_errors {x u v w g D : ℝ} (hg : 1≤g)
    (ha : |x-u/g|≤D) (hb : |u-v|≤D) (hc : |v-w|≤D) :
    |x-w/g| ≤ 3*D := by
  have hh : |u/g-w/g|≤D+D := by
    rw [←sub_div,abs_div,abs_of_pos (by linarith : 0<g)]
    exact (div_le_self (abs_nonneg _) hg).trans ((abs_sub_le u v w).trans (add_le_add hb hc))
  apply (abs_sub_le x (u/g) (w/g)).trans
  exact (add_le_add ha hh).trans_eq (by ring)

private theorem cmp {n g q d : ℕ} (hq : 1≤q) (_hg : 0<g) (hd : d=(9-g)/2) :
    exp 10000 * (exp 100000 * Z n / (q:ℝ)^(((g:ℝ)+3)/4)) /
      (q:ℝ)^(((d:ℝ)+1)/2) ≤ exp 110000*Z n/(q:ℝ)^(13/4:ℝ) := by
  have hz := zpos n
  have hu : (1:ℝ)≤q := by exact_mod_cast hq
  have he : (8:ℝ)≤(g:ℝ)+2*d := by exact_mod_cast (show 8≤g+2*d by omega)
  rw [←mul_div_assoc,div_div,←mul_assoc,←exp_add]
  rw [←rpow_add (by positivity)]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
    (exp_le_exp.mpr (by norm_num : (10000:ℝ)+100000 ≤ 110000)) hz.le) (by positivity)
    |>.trans (div_le_div_of_nonneg_left (by positivity) (by positivity)
      (rpow_le_rpow_of_exponent_le hu (by linarith)))

theorem profile_bound {n g q b : ℕ} (h : (800:ℝ) ≤ log (n:ℝ)) (lo : Explicit.Lower n) (eq : n=g*q)
    (hg : 0<g) (hi : g≤9) (hb : b≤7) (env : ∀ m : ℕ, q≤m → (m:ℝ) ≤ q + 2000*√q →
      partitionPart g m ≤ exp 100000 * Z n / (q:ℝ)^(((g:ℝ)+3)/4)) :
    (q.totient:ℝ)* |(localCount g b q:ℝ) -
      (∑ i ∈ range ((9-g)/2+1), (DeepNewton.coeff (DeepProfile.stencil g b) i:ℝ)*
        delta (partitionPart g) i q)/(g:ℝ)| ≤ 3 * (exp 110100 * remainderScale n / 1000) := by
  have hq : 10^50 ≤ q := by have := row_q h eq (by omega); omega
  have ht := weight_rows h lo eq hg hi
  have hp := Explicit.row_length hg hi hb
  have hbnd := endpoint_explicit hg hi hb hq
  rw [DeepProfile.exact_stencil hg (by omega) (by omega)] at hbnd
  have hz := zpos n
  have hU : 0 ≤ exp 100000 * Z n / (q:ℝ)^(((g:ℝ)+3)/4) := by positivity
  have hny := (newton_bound (q:=q) (d:=(9-g)/2) hg hi hb (by omega) (by omega) hU env).trans
    (cmp (by omega) hg rfl)
  rw [eq] at hny
  have hb' := balance_explicit hg hi hb hq
  unfold Balance.error at hb'
  have hc := combine_errors (by exact_mod_cast hg : (1:ℝ)≤g) hb' hbnd hny
  apply (mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg q.totient)).trans
  rw [eq] at ht ⊢
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left ht (by norm_num)
end
end A002956.Low
