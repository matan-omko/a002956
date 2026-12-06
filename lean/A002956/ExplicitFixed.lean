import A002956.ExplicitCover
import A002956.EffectivePower

namespace A002956.Explicit
open Real Elementary SieveRates Euler LiftedParts Descent Finset Majorant
noncomputable section
variable {n g b : ℕ}

def H : ℝ := exp (10^30)

theorem hlarge : 10^20 ≤ H := by
  unfold H
  linarith [add_one_le_exp ((10:ℝ)^30)]

theorem hpos : 0 < H := by linarith [hlarge]

/-- One explicit shifted-partition inequality. Only bounded g and b enter. -/
def Shift (n : ℕ) : Prop :=
  ∀ g b : ℕ, 0<g → g≤41600000 → b≤41600000 → g∣n → 9 ≤ quarterCost g b →
    partitionPart g (argument b (n/g)) * ((n/g:ℕ):ℝ)^colorOrder g ≤ H * partitionPart 1 n

theorem price_le (hg : 0<g) (hi : g≤41600000) (hb : b≤41600000) : price g b ≤ H := by
  have hk : (Nat.card (KernelCode g):ℝ) ≤ (4:ℝ)^g := by exact_mod_cast kernel_card g
  apply (mul_le_mul hk (coefficient_simple hg b) (by positivity) (by positivity)).trans
  have he : (4:ℝ)^g = exp (g*log 4) := by rw [exp_nat_mul,exp_log (by norm_num)]
  rw [he,Z,← exp_add,H,exp_le_exp]
  have h1 : (g:ℝ) ≤ 41600000 := by exact_mod_cast hi
  have h2 : √(↑(g*b):ℝ) ≤ 41600000 := sqrt_le_iff.mpr ⟨by norm_num,by
    exact_mod_cast (show g*b ≤ 41600000^2 by nlinarith)⟩
  linarith [mul_le_mul constants.2 h2 (sqrt_nonneg _) (by norm_num),
    mul_le_mul h1 (log_le_sub_one_of_pos (by norm_num : (0:ℝ)<4))
      (log_nonneg (by norm_num)) (by norm_num)]

private theorem term_bound (h : Large n) (u : Shift n) (hg : 0<g)
    (hi : g≤41600000) (hb : b≤41600000) (drop : 9≤quarterCost g b) :
    retainedBound g b n ≤ H^3 * remainderScale n := by
  have hprice : 0 ≤ price g b := by unfold price; positivity
  have rg : (0:ℝ)<g := by exact_mod_cast hg
  have hn : 10^18 ≤ n := by
    have hv := power h (a:=1) (C:=10^18) (by norm_num) (by norm_num)
    rw [rpow_one] at hv
    exact_mod_cast hv
  have hc : (g:ℝ)^((↑(9:ℕ):ℝ)/4) * price g b * H ≤ H^3 := by
    have he : (g:ℝ)^((↑(9:ℕ):ℝ)/4) ≤ H := by
      rw [Real.rpow_def_of_pos rg,H,exp_le_exp]
      have h1 : (g:ℝ) ≤ 41600000 := by exact_mod_cast hi
      push_cast
      linarith [log_le_sub_one_of_pos rg]
    have hh := hpos
    rw [pow_succ,sq]
    exact mul_le_mul (mul_le_mul he (price_le hg hi hb) hprice hh.le) le_rfl hh.le (by positivity)
  have hz : 0 ≤ Deep.err 9 n := by unfold Deep.err scale; positivity
  rw [← Deep.recover_scale]
  apply le_trans _ (mul_le_mul_of_nonneg_right hc hz)
  by_cases hd : g∣n
  · have hparts := u g b hg hi hb hd drop
    obtain ⟨q,rfl⟩ := hd
    rw [Nat.mul_div_cancel_left _ hg] at hparts
    have hq : b+2<q := by
      by_contra! hh
      have hle := Nat.mul_le_mul hi (show q≤41600002 by omega)
      omega
    have rq : (1:ℝ)≤q := by exact_mod_cast (show 0<q by omega)
    have qp : (0:ℝ)<q := by exact_mod_cast (show 0<q by omega)
    have cost : (((9:ℕ):ℝ)/4) ≤ colorOrder g+(depth b:ℝ)/2 := by
      rw [cost_eq hg]
      have : ((9:ℕ):ℝ) ≤ quarterCost g b := by exact_mod_cast drop
      exact div_le_div_of_nonneg_right this (by norm_num)
    have hp := fixed_half_powers (g:=g) (b:=b) (q:=q) (by omega)
    have bound : (partBound g q b (Nat.sqrt q):ℝ)*(q:ℝ)^(((9:ℕ):ℝ)/4) ≤ price g b*H*partitionPart 1 (g*q) := by
      calc
        _ ≤ (partBound g q b (Nat.sqrt q):ℝ)*(q:ℝ)^(colorOrder g+(depth b:ℝ)/2) :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le rq cost) (by positivity)
        _ = ((partBound g q b (Nat.sqrt q):ℝ)*(q:ℝ)^((depth b:ℝ)/2))*(q:ℝ)^colorOrder g := by
          rw [Real.rpow_add qp]; ring
        _ ≤ _ := (mul_le_mul_of_nonneg_right hp (by positivity : 0≤(q:ℝ)^colorOrder g)).trans
          (by rw [mul_assoc,mul_assoc]; exact mul_le_mul_of_nonneg_left hparts hprice)
    have tg : (q.totient:ℝ)≤(g*q).totient := by
      exact_mod_cast Nat.le_of_dvd (Nat.totient_pos.mpr (Nat.mul_pos hg (show 0<q by omega)))
        (Nat.totient_dvd_of_dvd (dvd_mul_left q g))
    have compare := mul_le_mul tg bound (by positivity) (by positivity)
    simp only [retainedBound,if_pos (dvd_mul_right g q),Nat.mul_div_cancel_left _ hg]
    unfold Deep.err scale
    rw [← mul_div_assoc, mul_one, ← mul_div_assoc, le_div_iff₀ (by positivity)]
    rw [Nat.cast_mul,Real.mul_rpow rg.le qp.le]
    unfold partitionPart at compare
    convert mul_le_mul_of_nonneg_left compare (by positivity : (0:ℝ) ≤ (g:ℝ)^(((9:ℕ):ℝ)/4)) using 1 <;> ring

  · rw [retainedBound,if_neg hd]
    exact mul_nonneg (mul_nonneg (mul_nonneg (by positivity) hprice) hpos.le) hz

theorem finite_cost (h : Large n) (u : Shift n) :
    DeepTail.finiteCost 9 41600000 n ≤ H^4*remainderScale n := by
  let A : ℕ := 41600000
  let V := H^3*remainderScale n
  have hp := hpos
  have hv : 0 ≤ V := by unfold V remainderScale scale rate; positivity
  have row (g : ℕ) (hg : g ∈ Icc 1 A) :
      (∑ b ∈ DeepTail.shortSet 9 A g, retainedBound g b n) ≤ (↑(A+1:ℕ):ℝ) * V := by
    have hc : (DeepTail.shortSet 9 A g).card ≤ A+1 :=
      (card_le_card (filter_subset _ (range _))).trans_eq (card_range _)
    apply le_trans _ (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hc) hv)
    rw [← nsmul_eq_mul,← sum_const]
    apply sum_le_sum
    intro b hb
    exact term_bound h u (mem_Icc.mp hg).1 (mem_Icc.mp hg).2
      (Nat.le_of_lt_succ (mem_range.mp (mem_filter.mp hb).1)) (mem_filter.mp hb).2
  apply (sum_le_sum row).trans
  rw [sum_const,nsmul_eq_mul, Nat.card_Icc,← mul_assoc]
  have hc : ((↑(A+1-1:ℕ):ℝ)*↑(A+1:ℕ)) ≤ H :=
    le_trans (by unfold A; norm_num) hlarge
  apply (mul_le_mul_of_nonneg_right hc hv).trans_eq
  unfold V
  ring

end
end A002956.Explicit
