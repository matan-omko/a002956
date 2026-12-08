import DivisorCost
import FiniteLaw

/-! # Uniform control of the cost error near a minimizing divisor -/
open Filter Finset Real
open scoped Topology
noncomputable section
namespace A002956.ArithmeticLaw

def rowLoss (n g : ℕ) :=
  √(g:ℝ) * (log (2*(g:ℝ)))^5 + √(n:ℝ)/(g:ℝ)^2 +
    (g:ℝ)^2/√(n:ℝ) + log (√(n:ℝ))

def logLoss (n : ℕ) := defectError 1 (√(n:ℝ)) (D n)

private lemma slope_quarter : (1:ℝ)/4 ≤ slope := by
  have h : (2:ℝ) ≤ √24 := by
    rw [le_sqrt (by norm_num) (by norm_num)]
    norm_num
  have ha := log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2⁻¹)
  rw [Real.log_inv] at ha
  unfold slope
  linarith [log_le_log (by norm_num : (0:ℝ)<2) h]

private lemma pole_quarter : (1:ℝ)/4 ≤ pole := by
  have h : √6 ≤ (3:ℝ) := by
    rw [sqrt_le_iff]
    norm_num
  have hl : 1 ≤ π / √6 := by
    rw [le_div_iff₀ (by positivity)]
    linarith [pi_gt_three]
  unfold pole
  linarith

private lemma near_bounds {n g : ℕ} (hg : g ∈ small n) (hl : cost n g ≤ 4*D n) :
    (g:ℝ) ≤ 16 * D n ∧ √(n:ℝ)/(g:ℝ) ≤ 16 * D n := by
  constructor
  · linarith only [hl,slope_le_cost hg,mul_le_mul_of_nonneg_right slope_quarter (Nat.cast_nonneg g)]
  · have he := pole_le_cost hg
    rw [mul_div_assoc] at he
    linarith only [hl,he,mul_le_mul_of_nonneg_right pole_quarter
      (show 0 ≤ √(n:ℝ)/(g:ℝ) by positivity)]

private lemma near_root {n g : ℕ} (hg : g ∈ small n) (hl : cost n g ≤ 4*D n) :
    √(n:ℝ) ≤ (16*D n)^2 := by
  obtain ⟨h1,h2⟩ := near_bounds hg hl
  have hp : 0 < (g:ℝ) := by exact_mod_cast small_pos hg
  have hs := (div_le_iff₀ hp).mp h2
  exact hs.trans ((mul_le_mul_of_nonneg_left h1 (hp.le.trans h1)).trans_eq (sq _).symm)

private lemma log_base {n : ℕ} (hd : 16 ≤ D n) :
    1 ≤ log (2 * D n) := by
  apply (le_log_iff_exp_le (by linarith : 0 < 2 * D n)).mpr
  linarith [exp_one_lt_d9]

private lemma log_weight {n : ℕ} (hd : 16 ≤ D n) :
    log (2 * D n) ≤ √(D n) * log (2 * D n)^5 := by
  have h := log_base hd
  have hp : 1 ≤ √(D n) := by
    apply le_sqrt_of_sq_le
    linarith
  have he : log (2 * D n) ≤ log (2 * D n)^5 := le_self_pow₀ h (by norm_num)
  exact he.trans (le_mul_of_one_le_left (by positivity) hp)

private lemma near_logs {n g : ℕ} (hn : 0 < n) (hd : 16 ≤ D n)
    (hg : g ∈ small n) (hl : cost n g ≤ 4*D n) :
    log (√(n:ℝ)) ≤ 4*log (2*D n) := by
  have h : 16 * D n ≤ (2 * D n)^2 := by nlinarith
  have hr := (near_root hg hl).trans (pow_le_pow_left₀ (by linarith) h 2)
  have he := log_le_log (by positivity) hr
  rw [Real.log_pow,Real.log_pow] at he
  norm_num at he
  linarith

theorem rowLoss_bound {n g : ℕ} (hn : 0 < n) (hd : 16 ≤ D n)
    (hg : g ∈ small n) (hl : cost n g ≤ 4*D n) :
    rowLoss n g ≤ 512 * logLoss n := by
  have gp : 0 < (g:ℝ) := by exact_mod_cast small_pos hg
  have dp : 0 < D n := by linarith
  obtain ⟨h1,h2⟩ := near_bounds hg hl
  have hb : √(g:ℝ) ≤ 4 * √(D n) := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [sq_sqrt gp.le,mul_pow,sq_sqrt dp.le]
    linarith
  have hlg : 0 ≤ log (2*(g:ℝ)) := by
    apply log_nonneg
    have : 1 ≤ (g:ℝ) := by exact_mod_cast small_pos hg
    linarith
  have ha : log (2*(g:ℝ)) ≤ 2 * log (2 * D n) := by
    have he := log_le_log (by positivity : 0 < 2*(g:ℝ))
      (show 2*(g:ℝ) ≤ (2 * D n)^2 by nlinarith)
    rw [Real.log_pow] at he
    norm_num at he
    exact he
  have hp := mul_le_mul hb (pow_le_pow_left₀ hlg ha 5) (by positivity) (by positivity)
  have hq : √(n:ℝ)/(g:ℝ)^2 ≤ 256*(D n)^2/√(n:ℝ) := by
    rw [le_div_iff₀ (by positivity)]
    calc
      _ = (√(n:ℝ)/(g:ℝ))^2 := by ring
      _ ≤ (16 * D n)^2 := pow_le_pow_left₀ (by positivity) h2 _
      _ = _ := by ring
  have hr := div_le_div_of_nonneg_right (pow_le_pow_left₀ gp.le h1 2) (sqrt_nonneg (n:ℝ))
  have ht := log_weight hd
  have hv := log_base hd
  have hu := near_logs hn hd hg hl
  unfold rowLoss logLoss defectError
  simp only [mul_pow,show (16:ℝ)^2=256 by norm_num,
    mul_div_assoc] at hr hq
  linarith only [hp,hq,hr,ht,hv,hu]

theorem cardLoss_bound {n : ℕ} (hn : 0 < n) (hd : 16 ≤ D n) :
    log (((small n).card:ℝ)+1) ≤ 9 * logLoss n := by
  obtain ⟨g,hg,he⟩ := D_eq hn
  have hl := near_logs hn hd hg (by linarith : cost n g ≤ 4*D n)
  have hcard : ((small n).card:ℝ) ≤ (n:ℝ) := by
    have hs : small n ⊆ Icc 1 n := by
      intro a ha
      exact mem_Icc.mpr ⟨small_pos ha,Nat.le_of_dvd hn ((mem_small hn).mp ha).1⟩
    exact_mod_cast (show (small n).card ≤ n by simpa [Nat.card_Icc] using card_le_card hs)
  have ho : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have he1 := log_le_log (show 0 < ((small n).card:ℝ)+1 by positivity)
    (show ((small n).card:ℝ)+1 ≤ 2*(n:ℝ) by linarith)
  rw [log_mul (by norm_num) (by positivity)] at he1
  rw [Real.log_sqrt (by positivity)] at hl
  have ho2 := log_le_log (by norm_num : (0:ℝ) < 2) (show 2 ≤ 2 * D n by linarith)
  have ht := log_weight hd
  unfold logLoss defectError
  linarith [div_nonneg (sq_nonneg (D n)) (sqrt_nonneg (n:ℝ))]

end A002956.ArithmeticLaw
