import KernelGrowth

/-! Summation of the denominator-one saddles, uniformly in the retained
divisors. The summation loss is absorbed before taking logarithms. -/
namespace A002956.Correction
noncomputable section
open ArithmeticLaw Real Filter Finset

def upperLoss (n g : ℕ) :=
  √(g:ℝ) + (g:ℝ)^2/√(n:ℝ) + log (n:ℝ)

theorem summation_loss {n g : ℕ} (hn : 2 ≤ n) (hg : g ∣ n) {E : ℝ} :
    ((n:ℝ)+1)^3 * ((g:ℝ)*exp E) ≤ exp (E + 7*log (n:ℝ)) := by
  have hp : (2:ℝ) ≤ n := by exact_mod_cast hn
  have h1 : (n:ℝ)+1 ≤ (n:ℝ)^2 := by nlinarith
  have h2 : (g:ℝ) ≤ n := by exact_mod_cast Nat.le_of_dvd (by omega) hg
  rw [exp_add,show (7:ℝ) = ((7:ℕ):ℝ) by norm_num,exp_nat_mul,
    exp_log (by linarith : (0:ℝ) < n)]
  calc
    _ ≤ ((n:ℝ)^2)^3 * ((n:ℝ)*exp E) := by gcongr
    _ = _ := by ring

theorem sum_upper {n m g : ℕ} {K : ℝ} (hn : 2 ≤ n) (hg : g ∣ n)
    (hc : secondaryRow m n g ≤ ((n:ℝ)+1)^3 * rowWeight n g *
      ∑ j ∈ range g, (if 24*(j+1)<g then zeroTerm n g (j+1) else 0))
    (hu : ∀ j : ℕ, 0 < j → 24*j < g →
        rowWeight n g * zeroTerm n g j ≤ exp (-cost n g + K*upperLoss n g)) :
    secondaryRow m n g ≤ exp (-cost n g + (K+7)*upperLoss n g) := by
  apply hc.trans
  rw [mul_assoc,mul_sum]
  have h : ∑ j ∈ range g, rowWeight n g *
      (if 24*(j+1)<g then zeroTerm n g (j+1) else 0) ≤
      ∑ _ ∈ range g, exp (-cost n g + K*upperLoss n g) := by
    apply sum_le_sum
    intro j _
    split
    · next hj => exact hu _ (by omega) hj
    · rw [mul_zero]; exact (exp_pos _).le
  rw [sum_const,card_range,nsmul_eq_mul] at h
  apply (mul_le_mul_of_nonneg_left h (by positivity : (0:ℝ) ≤ ((n:ℝ)+1)^3)).trans
  apply (summation_loss hn hg).trans
  apply exp_monotone
  have hL : log (n:ℝ) ≤ upperLoss n g := le_add_of_nonneg_left (by positivity)
  linarith

theorem absorb_upper {K : ℝ} (hk : 0 < K) :
    ∀ᶠ n : ℕ in atTop, ∀ g ∈ small n, (g:ℝ) ≤ (1 / exp (16*K)) * √(n:ℝ) →
      K*upperLoss n g ≤ cost n g / 2 := by
  filter_upwards [eventually_ge_atTop 1,log_le_D (show 0 < 1/(4*K) by positivity)] with n hn hd
  intro g hg hh
  have hg' := small_pos hg
  have hgp : 0 < (g:ℝ) := by positivity
  have h1 : 1 ≤ (g:ℝ) := by exact_mod_cast hg'
  have h2 : 0 < √(n:ℝ) := by positivity
  have h3 : (g:ℝ)^2/√(n:ℝ) ≤ g := by
    rw [div_le_iff₀ h2,sq]
    exact mul_le_mul_of_nonneg_left (mem_filter.mp hg).2 hgp.le
  have h4 : √(g:ℝ) ≤ g := by
    rw [sqrt_le_iff]
    exact ⟨hgp.le,by nlinarith⟩
  have h5 : 16*K ≤ log (√24 * √(n:ℝ) / g) := by
    apply (le_log_iff_exp_le (by positivity)).mpr
    rw [le_div_iff₀ hgp,mul_comm]
    rw [one_div,inv_mul_eq_div] at hh
    exact ((le_div_iff₀ (exp_pos _)).mp hh).trans (le_mul_of_one_le_left h2.le
      (one_le_sqrt.mpr (by norm_num)))
  have hc : 8*K*g ≤ cost n g := by
    apply le_trans _ (le_add_of_nonneg_right
      (by positivity : 0 ≤ 24*(π/√6)*√(n:ℝ)/g))
    nlinarith [mul_le_mul_of_nonneg_left h5 hgp.le]
  have hlo : (4*K)*log (n:ℝ) ≤ cost n g := by
    rw [one_div,inv_mul_eq_div] at hd
    exact ((le_div_iff₀' (by positivity : 0<4*K)).mp hd).trans (D_le hg)
  unfold upperLoss
  nlinarith [mul_le_mul_of_nonneg_left (add_le_add h4 h3) hk.le]

theorem upperLoss_le {n g : ℕ} (hn : 0<n) (hg : 24<g) :
    upperLoss n g ≤ 2*rowLoss n g := by
  have hp : (24:ℝ) < g := by exact_mod_cast hg
  have h0 : (1:ℝ) ≤ log (2*(g:ℝ)) := by
    apply (le_log_iff_exp_le (by positivity)).mpr
    linarith [exp_one_lt_d9]
  have h1 := le_mul_of_one_le_right (sqrt_nonneg (g:ℝ)) (one_le_pow₀ h0 (n:=5))
  have h2 : 0 ≤ (g:ℝ)^2/√(n:ℝ) := by positivity
  have h3 : 0 ≤ √(n:ℝ)/(g:ℝ)^2 := by positivity
  unfold upperLoss rowLoss
  rw [log_sqrt (by positivity)]
  linarith [sqrt_nonneg (g:ℝ)]

theorem log_row {m n g : ℕ} {K : ℝ} (hn : 0 < n) (hs : 2*m^2 ≤ n)
    (hm : g ∈ rows m n) (hg : 24 < g) (hk : 0 < K)
    (hl : exp (-cost n g - K*rowLoss n g) ≤ rowWeight n g * zeroTerm n g 1)
    (hu : secondaryRow m n g ≤ exp (-cost n g + (K+7)*upperLoss n g)) :
    |log (secondaryRow m n g) + cost n g| ≤ 2*(K+7)*rowLoss n g := by
  have hp := (secondaryRow_pos_iff hs hm).mpr hg
  have h1 := (le_log_iff_exp_le hp).mpr (hl.trans (single_lower hs hm hg))
  have h2 := (log_le_iff_le_exp hp).mpr hu
  have h3 := upperLoss_le hn hg
  have h4 : 0 ≤ upperLoss n g := add_nonneg (by positivity)
    (log_nonneg (by exact_mod_cast hn : (1:ℝ) ≤ n))
  rw [abs_le]
  constructor
  · nlinarith [mul_le_mul_of_nonneg_left (show 0 ≤ rowLoss n g by linarith) hk.le]
  · nlinarith [mul_le_mul_of_nonneg_left h3 (by positivity : 0 ≤ K+7)]

end
end A002956.Correction
