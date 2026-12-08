import CorrectionDefs
import A002956.Coefficient

/-! Polynomial losses from the row weight and the partition prefactor. -/
open Real
namespace A002956.Correction
noncomputable section

private theorem natural_log_bounds {m n : ℕ} (hm : 0 < m) (hl : m ≤ n) :
    0 ≤ log (m:ℝ) ∧ log (m:ℝ) ≤ log (n:ℝ) :=
  ⟨log_nonneg (by exact_mod_cast hm), Real.log_le_log (by positivity) (by exact_mod_cast hl)⟩

private theorem small_log {x : ℝ} (hl : 1 ≤ x) (hu : x ≤ 8) :
    0 ≤ log x ∧ log x ≤ 10 :=
  ⟨log_nonneg hl, by linarith [Real.log_le_sub_one_of_pos (show 0 < x by linarith)]⟩

theorem weight_bounds {n g : ℕ} (hn : 0 < n) (hd : g ∣ n) :
    |log (rowWeight n g) + 2 * (π / √6) * √(n:ℝ)| ≤ 10 + 4 * log (n:ℝ) := by
  have hg := Nat.pos_of_dvd_of_pos hd hn
  have hgn := Nat.le_of_dvd hn hd
  have hq := Nat.div_pos hgn hg
  have htn := Nat.totient_pos.mpr hn
  have htq := Nat.totient_pos.mpr hq
  have hx := natural_log_bounds hn (le_refl n)
  have h₁ := natural_log_bounds hg hgn
  have h₂ := natural_log_bounds htn (Nat.totient_le _)
  have h₃ := natural_log_bounds htq ((Nat.totient_le _).trans (Nat.div_le_self n g))
  have h₄ := small_log (show 1 ≤ 4 * √3 by
      have : (1:ℝ) ≤ √3 := Real.le_sqrt_of_sq_le (by norm_num)
      linarith) (by
      have : √3 ≤ 2 := by norm_num [Real.sqrt_le_iff]
      linarith)
  have hz : π * √(2*(n:ℝ)/3) = 2*(π/√6)*√(n:ℝ) := by
    rw [show 2*(n:ℝ)/3 = 2^2 / 6 * n by ring, Real.sqrt_mul (by norm_num),
      Real.sqrt_div (by norm_num), Real.sqrt_sq (by norm_num)]
    ring
  unfold rowWeight Leading.main
  rw [Real.log_div (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity),
    Real.log_div (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity), Real.log_exp, hz]
  rw [abs_le]
  constructor <;> linarith

theorem partition_bounds {g j : ℕ} (hg : 0 < g) (hp : 0 < partitions g j) :
    0 ≤ log (2*π*(partitions g j:ℝ)) ∧
      log (2*π*(partitions g j:ℝ)) ≤ 10 + 4 * √(g:ℝ) * √(j:ℝ) := by
  have hπ := small_log (show 1 ≤ 2*π by linarith [Real.pi_gt_three])
    (by linarith [Real.pi_lt_four])
  have hp' : 0 < (partitions g j:ℝ) := by positivity
  have he := Real.log_le_log hp' (Euler.coefficient_simple hg j)
  rw [Descent.Z,Real.log_exp,Nat.cast_mul,Real.sqrt_mul (by positivity)] at he
  have h : Elementary.c ≤ 4 := by
    have h₂ : √24 ≤ 5 := by norm_num [Real.sqrt_le_iff]
    unfold Elementary.c
    linarith [mul_le_mul Real.pi_lt_four.le h₂ (Real.sqrt_nonneg _) (by norm_num)]
  rw [Real.log_mul (by positivity) hp'.ne']
  refine ⟨add_nonneg hπ.1 (log_nonneg (by exact_mod_cast hp)), ?_⟩
  linarith [mul_le_mul_of_nonneg_right h
    (show 0 ≤ √(g:ℝ)*√(j:ℝ) by positivity)]

end
end A002956.Correction
