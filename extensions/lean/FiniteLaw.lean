import SharpLaw

/-!
# A finite estimate at the minimizing divisor

An exponential bound at half the true cost suffices away from the
minimum. Only the terms within a factor four of the least cost require
their accurate exponential estimate.
-/
open Real Finset
noncomputable section
namespace A002956.ArithmeticLaw

variable {ι : Type*} {S : Finset ι} {j : ι} {L a : ι → ℝ} {r D E K R : ℝ}

/-- Explicit two-sided error including the finite cost of summation.
The lower estimate is needed only for one minimizer. -/
theorem finite_log (hj : j ∈ S) (hd : 0 ≤ D) (he : 0 ≤ E)
    (hmin : ∀ i ∈ S, D ≤ L i)
    (hn : ∀ i ∈ S, 0 ≤ a i)
    (hc : ∀ i ∈ S, a i ≤ exp (-(L i)/2))
    (hl : exp (-D-E) ≤ a j)
    (hu : ∀ i ∈ S, L i ≤ 4*D → a i ≤ exp (-(L i)+E))
    (hr : |r - ∑ i ∈ S, a i| ≤ exp (-D-E)/2) :
    0 < r ∧ |log r + D| ≤ E + log ((S.card:ℝ)+1) := by
  have ha (i : ι) (hi : i ∈ S) : a i ≤ exp (-D+E) := by
    by_cases h : L i ≤ 4*D
    · exact (hu i hi h).trans (exp_le_exp.mpr (by linarith [hmin i hi]))
    · exact (hc i hi).trans (exp_le_exp.mpr (by linarith))
  have hs := (Finset.single_le_sum hn hj)
  have hb : ∑ i ∈ S, a i ≤ (S.card:ℝ) * exp (-D+E) := by
    apply (Finset.sum_le_sum ha).trans
    rw [sum_const, nsmul_eq_mul]
  obtain ⟨h1,h2⟩ := abs_le.mp hr
  have hm : exp (-D-E) ≤ exp (-D+E) := exp_le_exp.mpr (by linarith)
  have hx : exp (-D-E)/2 ≤ r := by linarith
  have hy : r ≤ ((S.card:ℝ)+1)*exp (-D+E) := by
    linarith [exp_pos (-D-E)]
  have hp : 0 < r := lt_of_lt_of_le (by positivity) hx
  have hcard : (1:ℝ) ≤ S.card := by exact_mod_cast (Finset.card_pos.mpr ⟨j,hj⟩)
  have hk := log_le_log (show (0:ℝ)<2 by norm_num)
    (show (2:ℝ) ≤ (S.card:ℝ)+1 by linarith)
  have lx := log_le_log (by positivity) hx
  have ly := log_le_log hp hy
  rw [log_div (by positivity) (by positivity), log_exp] at lx
  rw [log_mul (by positivity) (by positivity), log_exp] at ly
  exact ⟨hp,abs_le.mpr ⟨by linarith,by linarith⟩⟩

def defectError (K R x : ℝ) := K * (√x * log (2*x)^5 + x^2/R)

theorem defectError_nonneg (hk : 0 ≤ K) (hR : 0 ≤ R) (hd : 1 ≤ D) :
    0 ≤ defectError K R D := by
  have hlog := log_nonneg (show 1 ≤ 2*D by linarith)
  unfold defectError
  positivity

theorem defectError_mono (hk : 0 ≤ K) (hR : 0 < R) {x y : ℝ}
    (hx : 1 ≤ x) (hxy : x ≤ y) : defectError K R x ≤ defectError K R y := by
  have x0 : 0 ≤ x := by linarith
  have hlog := log_nonneg (show 1 ≤ 2*x by linarith)
  have hlog' := log_nonneg (show 1 ≤ 2*y by linarith)
  have hlogs := log_le_log (by linarith : 0 < 2*x) (show 2*x ≤ 2*y by linarith)
  unfold defectError
  exact mul_le_mul_of_nonneg_left (add_le_add
    (mul_le_mul (sqrt_le_sqrt hxy) (pow_le_pow_left₀ hlog hlogs 5)
      (pow_nonneg hlog _) (sqrt_nonneg _))
    (div_le_div_of_nonneg_right (pow_le_pow_left₀ x0 hxy _) hR.le)) hk

/-- Error raised uniformly to the four-times-minimum window. -/
theorem finite_log_effective (hj : j ∈ S) (hd : 1 ≤ D) (hk : 0 ≤ K) (hR : 0 < R)
    (hmin : ∀ i ∈ S, D ≤ L i)
    (hn : ∀ i ∈ S, 0 ≤ a i)
    (hc : ∀ i ∈ S, a i ≤ exp (-(L i)/2))
    (hl : exp (-D-defectError K R D) ≤ a j)
    (hu : ∀ i ∈ S, L i ≤ 4*D → a i ≤ exp (-(L i)+defectError K R (L i)))
    (hr : |r - ∑ i ∈ S, a i| ≤ exp (-D-defectError K R (4*D))/2) :
    0 < r ∧ |log r + D| ≤ defectError K R (4*D) + log ((S.card:ℝ)+1) := by
  apply finite_log hj (by linarith) (defectError_nonneg hk hR.le (by linarith)) hmin hn hc _ _ hr
  · exact (exp_le_exp.mpr
      (sub_le_sub_left (defectError_mono hk hR hd (by linarith)) _)).trans hl
  · intro i hi hb
    exact (hu i hi hb).trans
      (exp_le_exp.mpr (add_le_add le_rfl (defectError_mono hk hR (hd.trans (hmin i hi)) hb)))

lemma half_exp_error {ξ : ℝ} (hs : D+E+log 2 ≤ ξ*R)
    (hr : |r - ∑ i ∈ S, a i| ≤ exp (-ξ * R)) :
    |r - ∑ i ∈ S, a i| ≤ exp (-D-E)/2 := by
  apply hr.trans
  rw [le_div_iff₀ (by norm_num : (0:ℝ)<2)]
  calc
    exp (-ξ * R) * 2 = exp (-ξ * R + log 2) := by
      rw [exp_add,exp_log (by norm_num : (0:ℝ)<2)]
    _ ≤ exp (-D-E) := exp_le_exp.mpr (by linarith)

end A002956.ArithmeticLaw
