import A002956.QuantDefs

namespace A002956.Explicit
open Real Descent
noncomputable section

/-- The change of scale from quotient to modulus, including a totient
weight and room for a thousand separate summands. -/
theorem weight_rows {n g q : ℕ} (h : Range n) (lo : Lower n) (eq : n=g*q)
    (hg : 0<g) (hi : g≤9) :
    (q.totient:ℝ)*(exp (10^27) * Z n/(q:ℝ)^(13/4:ℝ)) ≤
    exp (10^28) * remainderScale n / 1000 := by
  have hn := h.huge.large.pos
  have hq : 0<q := by have := q_big h eq (by omega); omega
  have qp : (0:ℝ)<q := by exact_mod_cast hq
  have gp : (1:ℝ)≤g := by exact_mod_cast hg
  have gu : (g:ℝ)≤9 := by exact_mod_cast hi
  have hg3 : (g:ℝ)^(9/4:ℝ) ≤ (9:ℝ)^3 := by
    apply (rpow_le_rpow_of_exponent_le gp (by norm_num : (9/4:ℝ)≤↑(3:ℕ))).trans
    rw [rpow_natCast]; gcongr
  have he : exp (10^27) * (100*g*(g:ℝ)^(9/4:ℝ)*1000) ≤ exp (10^28) := by
    rw [mul_comm,← le_div_iff₀ (exp_pos _),← exp_sub]
    apply le_trans _ (add_one_le_exp _)
    calc
      _ ≤ 100*(9:ℝ)*9^3*1000 := by gcongr
      _ ≤ _ := by norm_num
  have ht : (q.totient:ℝ)≤n.totient := by
    exact_mod_cast Nat.le_of_dvd (Nat.totient_pos.mpr (Nat.cast_pos.mp hn))
      (Nat.totient_dvd_of_dvd (by rw [eq]; exact dvd_mul_left q g))
  have hz := zpos n
  have h0 : (0:ℝ)≤partitionPart 1 n := Nat.cast_nonneg _
  have hnq : (n:ℝ) = (g:ℝ)*q := by exact_mod_cast eq
  calc
    _ ≤ (n.totient:ℝ)*(exp (10^27) * (100 * (n:ℝ) * partitionPart 1 n)/(q:ℝ)^(13/4:ℝ)) := by
      unfold Lower at lo
      gcongr
    _ = exp (10^27) * (100*g*(g:ℝ)^(9/4:ℝ)*1000) * remainderScale n / 1000 := by
      unfold remainderScale scale rate partitionPart
      rw [show (13/4:ℝ)=1+9/4 by norm_num,rpow_add qp,rpow_one,hnq,
        mul_rpow (by positivity) qp.le]
      field_simp
      ring
    _ ≤ _ := by
      have hr : 0 ≤ remainderScale n := by unfold remainderScale scale rate; positivity
      gcongr

end
end A002956.Explicit
