import PositiveBessel

/-! An elementary two-sided estimate on a Poisson weight, with an
explicit lower bound in the central window. No Stirling formula is needed. -/
namespace A002956.PositiveStencil
open Real
noncomputable section

def exponentialTerm (y : ℝ) (k : ℕ) := y^k / (k.factorial:ℝ)

theorem exponentialTerm_pos {y : ℝ} (hy : 0 < y) (k : ℕ) :
    0 < exponentialTerm y k := by unfold exponentialTerm; positivity

theorem factorial_log_cap (k : ℕ) :
    log (k.factorial:ℝ) ≤ ((k:ℝ)+1)*log (k+1:ℝ) - k := by
  induction k with
  | zero => norm_num
  | succ k ih =>
    have hp : 0 < (k:ℝ)+1 := by positivity
    have hq : 0 < (k:ℝ)+1+1 := by positivity
    have h := Real.log_le_sub_one_of_pos (div_pos hp hq)
    rw [Real.log_div hp.ne' hq.ne'] at h
    have ht := mul_le_mul_of_nonneg_right h hq.le
    rw [sub_mul, sub_mul, div_mul_cancel₀ _ hq.ne'] at ht
    rw [Nat.factorial_succ, Nat.cast_mul, Real.log_mul (by positivity) (by positivity),
      Nat.cast_succ]
    linarith

/-- The penalty is at most (gap squared)/y, even beyond the central window. -/
theorem exponentialTerm_log_lower {y : ℝ} (hy : 0 < y) (k : ℕ) :
    y - log y - 1 - ((k:ℝ)+1-y)^2/y ≤ log (exponentialTerm y k) := by
  have hp : 0 < (k:ℝ)+1 := by positivity
  have h := Real.log_le_sub_one_of_pos (div_pos hp hy)
  rw [Real.log_div hp.ne' hy.ne'] at h
  have hu := mul_le_mul_of_nonneg_left h hp.le
  have he : ((k:ℝ)+1) * (((k:ℝ)+1) / y - 1) =
      ((k:ℝ)+1-y)^2/y + ((k:ℝ)+1-y) := by field_simp; ring
  rw [he] at hu
  rw [exponentialTerm, Real.log_div (by positivity) (by positivity), Real.log_pow]
  linarith [factorial_log_cap k]

theorem rise_gamma {ν : ℝ} (hv : 1 ≤ ν) (k : ℕ) :
    Gamma (ν+1) * rise ν k = Gamma (ν+k+1) := by
  induction k with
  | zero => simp [rise]
  | succ k ih =>
    rw [rise, ← mul_assoc, ih, Nat.cast_succ, ← add_assoc,
      Real.Gamma_add_one (show ν+k+1 ≠ 0 by linarith [Nat.cast_nonneg (α:=ℝ) k])]
    ring

def normalizedTerm (ν y : ℝ) (k : ℕ) :=
  exponentialTerm y k * (y^k / Gamma (ν+k+1))

theorem normalized_hasSum {ν d x y : ℝ} (hv : 1 ≤ ν) (hd : 0 ≤ d) (hx : 0 ≤ x)
    (hs : y^2 = d*x) :
    HasSum (normalizedTerm ν y) (kernel ν d x / Gamma (ν+1)) := by
  have hh := (coeff_summable (by linarith : 0 ≤ ν) hd x hx).hasSum.div_const (Gamma (ν+1))
  apply hh.congr_fun
  intro k
  unfold normalizedTerm exponentialTerm coeff
  rw [← rise_gamma hv, div_mul_div_comm, ← mul_pow, ← sq, hs, mul_pow]
  ring

theorem normalizedTerm_nonneg {ν y : ℝ} (hv : 1 ≤ ν) (hy : 0 < y) (k : ℕ) :
    0 ≤ normalizedTerm ν y k := by
  have h := Gamma_pos_of_pos (show 0 < ν+k+1 by linarith [Nat.cast_nonneg (α:=ℝ) k])
  unfold normalizedTerm exponentialTerm
  positivity

theorem normalizedTerm_le {ν y : ℝ} (hv : 1 ≤ ν) (hy : 0 < y) (k : ℕ) :
    normalizedTerm ν y k ≤ exponentialTerm y k * (exp y / y^⌊ν⌋₊) := by
  have hj : (1:ℝ) ≤ ⌊ν⌋₊ := by exact_mod_cast ((Nat.one_le_floor_iff _).mpr hv)
  have hlo := Nat.floor_le (by linarith : 0 ≤ ν)
  have hk : 0 ≤ (k:ℝ) := by positivity
  have hg : ((k+⌊ν⌋₊).factorial:ℝ) ≤ Gamma (ν+k+1) := by
    rw [← Real.Gamma_nat_eq_factorial, Nat.cast_add]
    exact Real.Gamma_strictMonoOn_Ici.monotoneOn (by show (2:ℝ) ≤ _; linarith)
      (by show (2:ℝ) ≤ _; linarith) (by linarith)
  unfold normalizedTerm
  apply mul_le_mul_of_nonneg_left _ (exponentialTerm_pos hy k).le
  apply le_trans (div_le_div_of_nonneg_left (by positivity) (by positivity) hg)
  apply (le_div_iff₀ (by positivity)).mpr
  rw [div_mul_eq_mul_div, ← pow_add]
  exact Real.pow_div_factorial_le_exp _ hy.le _

theorem normalizedTerm_ge {ν y : ℝ} (hv : 1 ≤ ν) (hy : 0 < y) (k : ℕ) :
    exponentialTerm y k * (exponentialTerm y (k+⌈ν⌉₊) / y^⌈ν⌉₊) ≤ normalizedTerm ν y k := by
  have hhi := Nat.le_ceil ν
  have hk : 0 ≤ (k:ℝ) := by positivity
  have hg : Gamma (ν+k+1) ≤ ((k+⌈ν⌉₊).factorial:ℝ) := by
    rw [← Real.Gamma_nat_eq_factorial, Nat.cast_add]
    exact Real.Gamma_strictMonoOn_Ici.monotoneOn (by show (2:ℝ) ≤ _; linarith)
      (by show (2:ℝ) ≤ _; linarith) (by linarith)
  unfold normalizedTerm
  apply mul_le_mul_of_nonneg_left _ (exponentialTerm_pos hy k).le
  have hG := Gamma_pos_of_pos (show 0 < ν+k+1 by linarith)
  apply le_trans _ (div_le_div_of_nonneg_left (by positivity) hG hg)
  rw [div_le_iff₀ (by positivity), div_mul_eq_mul_div, ← pow_add]
  exact le_rfl

end
end A002956.PositiveStencil
