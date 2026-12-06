import A002956.QuantDefs

namespace A002956.Explicit
open Real LiftedParts Descent
noncomputable section

private theorem argument_range {q b : ℕ} (hq : 1 ≤ q) (hb : b ≤ 41600000) :
    q ≤ argument b q ∧ (argument b q : ℝ) ≤ q + 10^17 * √q := by
  by_cases hz : b = 0
  · rw [argument,if_pos hz,hz,add_zero]; refine ⟨le_rfl,?_⟩
    exact le_add_of_nonneg_right (by positivity : (0:ℝ) ≤ 10^17 * √q)
  rw [argument,if_neg hz,shiftedSize]
  refine ⟨by omega,?_⟩
  have hc : (b:ℝ)+((b:ℝ)+1)*((b:ℝ)+1) ≤ 10^16 := by
    have u : (b:ℝ) ≤ 41600000 := by exact_mod_cast hb
    have hh := mul_self_le_mul_self (by positivity : (0:ℝ)≤b+1) (add_le_add_right u 1)
    nlinarith
  have hk : (((b/2:ℕ):ℝ)+1)*(b:ℝ) ≤ 10^16 := by
    exact_mod_cast (Nat.mul_le_mul (show b/2+1 ≤ 20800001 by omega) hb).trans
      (by norm_num : 20800001 * 41600000 ≤ 10^16)
  have hs : (Nat.sqrt q:ℝ) ≤ √q := le_sqrt_of_sq_le (by exact_mod_cast Nat.sqrt_le' q)
  have hr : (1:ℝ) ≤ √q := le_sqrt_of_sq_le (by norm_num; exact_mod_cast hq)
  have hm := mul_le_mul hs hk (by positivity) (sqrt_nonneg _)
  push_cast
  linarith only [hc,hm,hr]

private theorem shift_constant {g : ℕ} (hi : g ≤ 41600000) :
    exp (10^25) * (100 * (g:ℝ)) ≤ H := by
  have hhi : (g:ℝ) ≤ 41600000 := by exact_mod_cast hi
  have h1 : 100 * (g:ℝ) ≤ exp (10^10) := by linarith [add_one_le_exp ((10:ℝ)^10)]
  apply (mul_le_mul_of_nonneg_left h1 (exp_pos ((10:ℝ)^25)).le).trans
  rw [← exp_add,H,exp_le_exp]
  norm_num

/-- Uniform control of positive shifts covers every omitted pair in the fixed rectangle. -/
theorem quant_shift {n : ℕ} (h : Range n) (lo : Lower n)
    (hu : ∀ g q : ℕ, n=g*q → 0<g → g≤41600000 → Envelope n g q) : Shift n := by
  intro g b hg hi hb hd _
  obtain ⟨q,rfl⟩ := hd
  rw [Nat.mul_div_cancel_left _ hg]
  have hq : 1 ≤ q := by have := q_big h rfl hi; omega
  have hp : (0:ℝ)<q := by exact_mod_cast hq
  obtain ⟨hm,hm'⟩ := argument_range hq hb
  have hev := hu g q rfl hg hi _ hm hm'
  have hn : 0 ≤ partitionPart 1 (g*q) := by unfold partitionPart; positivity
  calc
    _ ≤ exp (10^25) * Z (g*q) / (q:ℝ)^(((g:ℝ)+3)/4) * (q:ℝ)^colorOrder g :=
      mul_le_mul_of_nonneg_right hev (by positivity)
    _ = exp (10^25) * Z (g*q) / (q:ℝ) := by
      rw [show ((g:ℝ)+3)/4=1+colorOrder g by unfold colorOrder; ring,
        rpow_add hp,rpow_one]
      have hu' := Real.rpow_pos_of_pos hp (colorOrder g)
      field_simp; ring
    _ ≤ exp (10^25) * (100 * (↑(g*q:ℕ):ℝ) * partitionPart 1 (g*q)) / (q:ℝ) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left lo (exp_pos _).le) hp.le
    _ = exp (10^25) * (100 * (g:ℝ)) * partitionPart 1 (g*q) := by
      rw [Nat.cast_mul]
      field_simp; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (shift_constant hi) hn

end
end A002956.Explicit
