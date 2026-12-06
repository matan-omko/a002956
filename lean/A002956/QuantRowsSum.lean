import A002956.QuantDefs
import A002956.DeepRecovery

namespace A002956.Explicit
open Finset Deep DeepProfile Real
noncomputable section

private def residual (g b q : ℕ) : ℝ :=
  (localCount g b q:ℝ) -
    (∑ i ∈ range ((9-g)/2+1), (DeepNewton.coeff (stencil g b) i:ℝ) *
      delta (partitionPart g) i q)/(g:ℝ)

private theorem residual_row {g n : ℕ} (hg : 0<g) (hi : g≤9) :
    Deep.localRow 9 g n - row 9 partitionPart g n =
      ∑ b ∈ kept 9 g, Deep.weight g (residual g b) n := by
  symm
  by_cases he : g ∣ n
  · simp only [residual,Deep.weight,Deep.localRow,row,he,ite_true,← mul_sum,sum_sub_distrib,
      ← sum_div,← mul_sub]
    congr 2
    rw [sum_comm,sum_div]
    apply sum_congr rfl
    intro j hj
    have hj' := mem_range.mp hj
    rw [stable (L:=9) hg (by omega),Rat.cast_div,Rat.cast_sum,Rat.cast_natCast,
      ← sum_mul,div_mul_eq_mul_div]
  · simp [Deep.weight,Deep.localRow,row,he]

/-- Sum at most nine defects in each of nine rows. This step uses only a
pointwise bound for each retained profile at this modulus. -/
theorem sum_profiles {n : ℕ} {B : ℝ} (hB : 0 ≤ B)
    (hp : ∀ {g q b : ℕ}, n = g*q → 0<g → g≤9 → b≤7 →
      (q.totient:ℝ)*|(localCount g b q:ℝ) -
        (∑ i ∈ range ((9-g)/2+1), (DeepNewton.coeff (stencil g b) i:ℝ) *
          delta (partitionPart g) i q)/(g:ℝ)| ≤ B) :
    |localSum 9 n - E n| ≤ 81*B := by
  rw [← recover_E,localSum,series,← sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  have hrow (g : ℕ) (hm : g∈Icc 1 9) :
      |Deep.localRow 9 g n - row 9 partitionPart g n| ≤ 9*B := by
    obtain ⟨hg,hi⟩ := mem_Icc.mp hm
    rw [residual_row hg hi]
    apply (abs_sum_le_sum_abs _ _).trans
    have hc : (kept 9 g).card ≤ 9 :=
      (card_le_card (filter_subset _ (range 9))).trans_eq (card_range _)
    apply le_trans _ (mul_le_mul_of_nonneg_right (by exact_mod_cast hc :
      ((kept 9 g).card:ℝ) ≤ 9) hB)
    rw [← nsmul_eq_mul,← sum_const]
    apply sum_le_sum
    intro b hb
    have hb' := mem_kept.mp hb
    have hb7 : b ≤ 7 := by unfold quarterCost at hb'; split at hb' <;> omega
    by_cases he : g ∣ n
    · obtain ⟨q,rfl⟩ := he
      rw [Deep.weight,if_pos (dvd_mul_right g q),Nat.mul_div_cancel_left _ hg,abs_mul,Nat.abs_cast]
      exact hp rfl hg hi hb7
    · simpa only [Deep.weight,if_neg he,abs_zero] using hB
  apply (sum_le_sum hrow).trans
  rw [sum_const,nsmul_eq_mul,show (Icc 1 9 : Finset ℕ).card = 9 by decide]
  push_cast
  exact le_of_eq (by ring)

end
end A002956.Explicit
