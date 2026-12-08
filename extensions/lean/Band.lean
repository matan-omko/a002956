import SharpElementary
import A002956.PowerLift

namespace A002956.Power.Gevrey

theorem band {g q m : ℕ} (hg : 0 < g) (hu : g ≤ m)
    (hn : 32*(m:ℝ) ≤ Real.sqrt (g*q:ℕ)) :
    g ≤ q ∧ 2*(1/Real.sqrt q) ≤ radius g m ∧ Real.sqrt m * x (g*q) ≤ 1 := by
  have gm : (g:ℝ) ≤ m := by exact_mod_cast hu
  have hp : 0 < (g:ℝ) := by exact_mod_cast hg
  have hm : 0 < (m:ℝ) := hp.trans_le gm
  have h : (m:ℝ) ≤ Real.sqrt (g*q:ℕ) := by linarith
  have hq : g ≤ q := by
    have he := Real.sq_sqrt (show (0:ℝ) ≤ ((g*q:ℕ):ℝ) by positivity)
    have ht := pow_le_pow_left₀ hp.le (gm.trans h) 2
    rw [he, sq, Nat.cast_mul] at ht
    exact_mod_cast (le_of_mul_le_mul_left ht hp)
  have qp : 0 < q := lt_of_lt_of_le hg hq
  refine ⟨hq, ?_, ?_⟩
  · rw [Nat.cast_mul, Real.sqrt_mul hp.le] at hn
    rw [radius, ← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
    linarith
  · apply le_of_sq_le_sq _ (by norm_num)
    rw [mul_pow, Real.sq_sqrt hm.le, x_pow, show ((2:ℕ):ℝ)/4=1/2 by norm_num,
      ← Real.sqrt_eq_rpow, ← mul_div_assoc, one_pow, mul_one, div_le_iff₀ (hm.trans_le h), one_mul]
    exact h

end A002956.Power.Gevrey
