import DivisorCost
import SharpLaw

/-!
# From individual positive divisor terms to the arithmetic remainder law

The upper estimate sums all the terms, allowing a loss of n. For the
lower estimate a single minimizing divisor suffices. The terms outside
the range of the local asymptotic are absorbed into the exponential error,
including when the minimizer itself is outside that range.
-/
noncomputable section
namespace A002956.ArithmeticLaw
open Filter Real Finset

/-- The arithmetic input separates the approximation of the signed
residual from the estimates on individual, nonnegative divisor terms. -/
structure Contributions (r : ℕ → ℝ) (a : ℕ → ℕ → ℝ) : Prop where
  residual : ∃ ξ : ℝ, 0 < ξ ∧ ∀ᶠ n : ℕ in atTop,
    |r n - ∑ g ∈ small n, a n g| ≤ exp (-ξ * √(n:ℝ))
  rows : ∀ ε : ℝ, 0 < ε → ε < 1 →
    ∃ G δ b : ℝ, 0 < G ∧ 0 < δ ∧ 0 < b ∧ ∀ᶠ n : ℕ in atTop,
      ∀ g ∈ small n, 0 ≤ a n g ∧
      ((G ≤ (g:ℝ) ∧ (g:ℝ) ≤ δ * √(n:ℝ)) →
        exp (-(1+ε) * cost n g) ≤ a n g ∧ a n g ≤ exp (-(1-ε) * cost n g)) ∧
      (((g:ℝ) < G ∨ δ * √(n:ℝ) < g) → a n g ≤ exp (-b * √(n:ℝ)))

private theorem log_le_scale {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, log (n:ℝ) ≤ ε * √(n:ℝ) := by
  let K : ℝ := √24 / 2 + 24 * (π / √6)
  have hk : 0 < K := by unfold K; positivity
  filter_upwards [eventually_ge_atTop (1:ℕ), log_le_D (div_pos he hk)] with n hn hlog
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hs : (1:ℝ) ≤ √(n:ℝ) := by
    simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hn'
  have h1 : 1 ∈ small n := (mem_small hn).mpr ⟨one_dvd _, by simpa using hs⟩
  have hcost : cost n 1 ≤ K * √(n:ℝ) := by
    unfold cost K
    simp only [Nat.cast_one, div_one]
    have hp : 0 < √24 * √(n:ℝ) := by
      have : 0 < √(n:ℝ) := zero_lt_one.trans_le hs
      positivity
    linarith [Real.log_le_sub_one_of_pos hp]
  apply hlog.trans
  apply (mul_le_mul_of_nonneg_left ((D_le h1).trans hcost) (div_pos he hk).le).trans
  rw [← mul_assoc, div_mul_cancel₀ _ hk.ne']

private theorem small_card {n : ℕ} (hn : 0 < n) : (small n).card ≤ n := by
  have h : small n ⊆ Icc 1 n := by
    intro g hg
    have hd := ((mem_small hn).mp hg).1
    exact mem_Icc.mpr ⟨Nat.pos_of_dvd_of_pos hd hn, Nat.le_of_dvd hn hd⟩
  exact (card_le_card h).trans (by rw [Nat.card_Icc]; omega)

private theorem row_error {b : ℝ} (hb : 0 < b) :
    ∀ᶠ n : ℕ in atTop, (n:ℝ) * exp (-b * √(n:ℝ)) + exp (-b * √(n:ℝ)) ≤
      exp (-(b/2) * √(n:ℝ)) := by
  filter_upwards [eventually_ge_atTop (2:ℕ), log_le_scale (show 0 < b/4 by positivity)]
    with n hn hlog
  have hn' : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hp : (0:ℝ) < n := by linarith
  have h2 := Real.log_le_log (by norm_num : (0:ℝ) < 2) hn'
  have h0 : 0 ≤ log (n:ℝ) := Real.log_nonneg (by linarith)
  have h : exp (log (n:ℝ) + -b * √(n:ℝ)) + exp (-b * √(n:ℝ)) ≤
      exp (-(b/2) * √(n:ℝ)) := exp_pair_le (by linarith) (by linarith)
  rwa [exp_add, exp_log hp] at h

/-- A positive sum on small divisors with the specified local estimates
satisfies a global signed envelope, even along arithmetic subsequences
where no small divisor is in the asymptotic range. -/
theorem Contributions.envelope {r : ℕ → ℝ} {a : ℕ → ℕ → ℝ}
    (h : Contributions r a) : Envelope atTop (fun n : ℕ => √(n:ℝ)) D r := by
  intro ε he he1
  have hhalf : 0 < ε/2 := by linarith
  obtain ⟨ξ, hξ, hres⟩ := h.residual
  obtain ⟨G, δ, b, hG, hδ, hb, hrow⟩ := h.rows (ε/2) hhalf (by linarith)
  obtain ⟨c, hc, hedge⟩ := edge_cost hG hδ
  let u := min ξ (min b c)
  have hu : 0 < u := lt_min hξ (lt_min hb hc)
  have huξ : u ≤ ξ := min_le_left _ _
  have hub : u ≤ b := (min_le_right _ _).trans (min_le_left _ _)
  have huc : u ≤ c := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨u/2, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop (1:ℕ), hres, hrow, row_error hu, log_le_D hhalf]
    with n hn hr ha herr hlog
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hp : (0:ℝ) < n := zero_lt_one.trans_le hn'
  have hD : 0 ≤ D n := nonneg_of_mul_nonneg_right ((Real.log_nonneg hn').trans hlog) hhalf
  have hs := Real.sqrt_nonneg (n:ℝ)
  have leak {v : ℝ} (hv : u ≤ v) : exp (-v * √(n:ℝ)) ≤ exp (-u * √(n:ℝ)) :=
    exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg hv) hs)
  have hr' := abs_le.mp (hr.trans (leak huξ))
  constructor
  · obtain ⟨g, hg, hd⟩ := D_eq hn
    have hsingle : a n g ≤ ∑ i ∈ small n, a n i :=
      single_le_sum (fun i hi => (ha i hi).1) hg
    have hlower : exp (-(1+ε) * D n) ≤ a n g + exp (-u * √(n:ℝ)) := by
      by_cases hmid : G ≤ (g:ℝ) ∧ (g:ℝ) ≤ δ * √(n:ℝ)
      · have hlow := ((ha g hg).2.1 hmid).1
        rw [← hd] at hlow
        apply le_add_of_le_of_nonneg _ (exp_pos _).le
        exact (exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by linarith) hD)).trans hlow
      · have hbad : (g:ℝ) < G ∨ δ * √(n:ℝ) < g := by
          simpa only [not_and_or, not_le] using hmid
        have hcost := (mul_le_mul_of_nonneg_right huc hs).trans (hedge n g hg hbad)
        rw [← hd] at hcost
        apply le_add_of_nonneg_of_le (ha g hg).1
        exact exp_le_exp.mpr (by nlinarith only [hcost, mul_nonneg he.le hD])
    have hle := le_mul_of_one_le_left (exp_pos (-u * √(n:ℝ))).le hn'
    linarith only [hr'.1, hsingle, hlower, hle, herr]
  · have hup : ∀ g ∈ small n, a n g ≤ exp (-(1-ε/2) * D n) + exp (-u * √(n:ℝ)) := by
      intro g hg
      by_cases hmid : G ≤ (g:ℝ) ∧ (g:ℝ) ≤ δ * √(n:ℝ)
      · apply le_add_of_le_of_nonneg _ (exp_pos _).le
        apply ((ha g hg).2.1 hmid).2.trans
        exact exp_le_exp.mpr (mul_le_mul_of_nonpos_left (D_le hg) (by linarith))
      · have hbad : (g:ℝ) < G ∨ δ * √(n:ℝ) < g := by
          simpa only [not_and_or, not_le] using hmid
        exact le_add_of_nonneg_of_le (exp_pos _).le (((ha g hg).2.2 hbad).trans (leak hub))
    have hcard : ((small n).card:ℝ) ≤ n := by exact_mod_cast small_card hn
    have hsum := sum_le_card_nsmul (small n) (fun g => a n g) _ hup
    rw [nsmul_eq_mul] at hsum
    have htotal := hsum.trans (mul_le_mul_of_nonneg_right hcard (by positivity))
    have hmain : (n:ℝ) * exp (-(1-ε/2) * D n) ≤ exp (-(1-ε) * D n) := by
      nth_rw 1 [← exp_log hp]
      rw [← exp_add]
      exact exp_le_exp.mpr (by linarith only [hlog])
    linarith only [hr'.2, htotal, hmain, herr]

end A002956.ArithmeticLaw
