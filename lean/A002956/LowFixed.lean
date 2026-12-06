import A002956.LowFixedPair
import A002956.LowRowsWeight

namespace A002956.Low
open Real Descent Finset
noncomputable section
variable {n g q b : ℕ}

set_option exponentiation.threshold 400 in
theorem weight_pair {n g q : ℕ} (h : (800:ℝ) ≤ log (n:ℝ)) (lo : Explicit.Lower n) (eq : n=g*q)
    (hg : 0<g) (hi : g≤41600000) :
    (q.totient:ℝ)*(exp 110000 * Z n/(q:ℝ)^(13/4:ℝ)) ≤
    exp 110300 * remainderScale n / 10000000000000000 := by
  have hn : 0 < (n:ℝ) := lt_trans zero_lt_one ((log_pos_iff (Nat.cast_nonneg n)).mp (by linarith))
  have hq : 0<q := by have := row_q h eq (by omega); omega
  have qp : (0:ℝ)<q := by exact_mod_cast hq
  have gp : (1:ℝ)≤g := by exact_mod_cast hg
  have gu : (g:ℝ)≤41600000 := by exact_mod_cast hi
  have hg3 : (g:ℝ)^(9/4:ℝ) ≤ (41600000:ℝ)^3 := by
    apply (rpow_le_rpow_of_exponent_le gp (by norm_num : (9/4:ℝ)≤↑(3:ℕ))).trans
    rw [rpow_natCast]; gcongr
  have he : exp 110000 * (100*g*(g:ℝ)^(9/4:ℝ)*10000000000000000) ≤ exp 110300 := by
    rw [mul_comm,← le_div_iff₀ (exp_pos _),← exp_sub]
    have he2 : (2:ℝ) ≤ exp 1 := by linarith [add_one_le_exp 1]
    calc
      _ ≤ 100*(41600000:ℝ)*41600000^3*10000000000000000 := by gcongr
      _ ≤ (2:ℝ)^300 := by norm_num
      _ ≤ (exp 1)^300 := pow_le_pow_left₀ (by norm_num) he2 _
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
    _ = exp 110000 * (100*g*(g:ℝ)^(9/4:ℝ)*10000000000000000) * remainderScale n / 10000000000000000 := by
      unfold remainderScale scale rate partitionPart
      rw [show (13/4:ℝ)=1+9/4 by norm_num,rpow_add qp,rpow_one,hnq,
        mul_rpow (by positivity) qp.le]
      field_simp
      ring
    _ ≤ _ := by
      have hr : 0 ≤ remainderScale n := by unfold remainderScale scale rate; positivity
      gcongr

theorem fixed_cost (h : (1000000:ℝ) ≤ log n) (lo : Explicit.Lower n) :
    finiteCost 9 41600000 n ≤ exp 110300 * remainderScale n := by
  let A : ℕ := 41600000
  let V := exp 110300 * remainderScale n / 10000000000000000
  have hv : 0 ≤ V := by unfold V remainderScale scale rate; positivity
  have row (g : ℕ) (hg : g ∈ Icc 1 A) :
      (∑ b ∈ DeepTail.shortSet 9 A g, retainedBound g b n) ≤ (↑(A+1:ℕ):ℝ) * V := by
    have hc : (DeepTail.shortSet 9 A g).card ≤ A+1 :=
      (card_le_card (filter_subset _ (range _))).trans_eq (card_range _)
    apply le_trans _ (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hc) hv)
    rw [← nsmul_eq_mul,← sum_const]
    apply sum_le_sum
    intro b hb
    obtain ⟨gp,gi⟩ := mem_Icc.mp hg
    obtain ⟨bb,drop⟩ := mem_filter.mp hb
    have bi := Nat.le_of_lt_succ (mem_range.mp bb)
    unfold retainedBound
    split
    · rename_i hd
      obtain ⟨q,eq⟩ := hd
      have ht := weight_pair (n:=n) (by linarith) lo eq gp gi
      rw [show n/g=q by rw [eq,Nat.mul_div_cancel_left _ gp]]
      exact (mul_le_mul_of_nonneg_left (part h eq gp gi bi drop) (Nat.cast_nonneg q.totient)).trans ht
    · exact hv
  apply (sum_le_sum row).trans
  rw [sum_const,nsmul_eq_mul, Nat.card_Icc,← mul_assoc]
  have hc : ((↑(A+1-1:ℕ):ℝ)*↑(A+1:ℕ)) ≤ 10000000000000000 := by unfold A; norm_num
  apply (mul_le_mul_of_nonneg_right hc hv).trans_eq
  unfold V
  ring
end
end A002956.Low
