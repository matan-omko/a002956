import A002956.QuantDefs

namespace A002956.Low
open Real Descent
noncomputable section

theorem row_q {n g q : ℕ} (h : (800:ℝ) ≤ log (n:ℝ)) (eq : n=g*q)
    (hi : g≤41600000) : 10^210 ≤ q := by
  have hn := (log_pos_iff (Nat.cast_nonneg n)).mp (show 0 < log (n:ℝ) by linarith)
  have hx : (2:ℝ)^800 ≤ n := by
    refine (pow_le_pow_left₀ (by norm_num) (show 2 ≤ exp 1 by linarith [add_one_le_exp 1]) 800).trans ?_
    rw [← exp_nat_mul, ← le_log_iff_exp_le (by linarith : 0 < (n:ℝ))]
    push_cast
    linarith
  have hy : 2^800 ≤ n := by exact_mod_cast hx
  by_contra! hq
  have := Nat.mul_le_mul hi hq.le
  omega

/-- The change of scale from quotient to modulus, including a totient
weight and room for a thousand separate summands. -/
theorem weight_rows {n g q : ℕ} (h : (800:ℝ) ≤ log (n:ℝ)) (lo : Explicit.Lower n) (eq : n=g*q)
    (hg : 0<g) (hi : g≤9) :
    (q.totient:ℝ)*(exp 110000 * Z n/(q:ℝ)^(13/4:ℝ)) ≤
    exp 110100 * remainderScale n / 1000 := by
  have hn : 0 < (n:ℝ) := lt_trans zero_lt_one ((log_pos_iff (Nat.cast_nonneg n)).mp (by linarith))
  have hq : 0<q := by have := row_q h eq (by omega); omega
  have qp : (0:ℝ)<q := by exact_mod_cast hq
  have gp : (1:ℝ)≤g := by exact_mod_cast hg
  have gu : (g:ℝ)≤9 := by exact_mod_cast hi
  have hg3 : (g:ℝ)^(9/4:ℝ) ≤ (9:ℝ)^3 := by
    apply (rpow_le_rpow_of_exponent_le gp (by norm_num : (9/4:ℝ)≤↑(3:ℕ))).trans
    rw [rpow_natCast]; gcongr
  have he : exp 110000 * (100*g*(g:ℝ)^(9/4:ℝ)*1000) ≤ exp 110100 := by
    rw [mul_comm,← le_div_iff₀ (exp_pos _),← exp_sub]
    have he2 : (2:ℝ) ≤ exp 1 := by linarith [add_one_le_exp 1]
    calc
      _ ≤ 100*(9:ℝ)*9^3*1000 := by gcongr
      _ ≤ (2:ℝ)^100 := by norm_num
      _ ≤ (exp 1)^100 := pow_le_pow_left₀ (by norm_num) he2 _
      _ ≤ _ := by rw [← exp_nat_mul,exp_le_exp]; norm_num
  have ht : (q.totient:ℝ)≤n.totient := by
    exact_mod_cast Nat.le_of_dvd (Nat.totient_pos.mpr (Nat.cast_pos.mp hn))
      (Nat.totient_dvd_of_dvd (by rw [eq]; exact dvd_mul_left q g))
  have hz := zpos n
  have h0 : (0:ℝ)≤partitionPart 1 n := Nat.cast_nonneg _
  have hnq : (n:ℝ) = (g:ℝ)*q := by exact_mod_cast eq
  calc
    _ ≤ (n.totient:ℝ)*(exp 110000 * (100 * (n:ℝ) * partitionPart 1 n)/(q:ℝ)^(13/4:ℝ)) := by
      unfold Explicit.Lower at lo
      gcongr
    _ = exp 110000 * (100*g*(g:ℝ)^(9/4:ℝ)*1000) * remainderScale n / 1000 := by
      unfold remainderScale scale rate partitionPart
      rw [show (13/4:ℝ)=1+9/4 by norm_num,rpow_add qp,rpow_one,hnq,
        mul_rpow (by positivity) qp.le]
      field_simp
      ring
    _ ≤ _ := by
      have hr : 0 ≤ remainderScale n := by unfold remainderScale scale rate; positivity
      gcongr

end
end A002956.Low
