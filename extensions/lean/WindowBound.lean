import WindowPolar
import WindowStability
import ShiftedBessel
import A002956.Parameters

/-! Uniform exponential replacement for the full signed partition window. -/
namespace A002956.Correction
noncomputable section
open Real Finset Filter

theorem W_full_at {m n : ℕ} (hn : 0 < n)
    (hl : log (n:ℝ) ≤ (1/40000) * √(n:ℝ)) (hm : 10000000*(m:ℝ) ≤ √(n:ℝ)) :
    |W m n - full m n| ≤ exp (-(1/20000)*√(n:ℝ)) := by
  have hs : m^2 ≤ n := by
    have hh : (m:ℝ) ≤ √(n:ℝ) := by linarith [Nat.cast_nonneg (α:=ℝ) m]
    exact_mod_cast (Real.le_sqrt (by positivity : 0 ≤ (m:ℝ)) (by positivity)).mp hh
  rw [W,← polar_window hs]
  apply (window_stability (E:=exp (-(1/10000)*√(n:ℝ))) hn hs (exp_pos _).le ?_).trans
  · have h1 : (m:ℝ)+1 ≤ exp (m:ℝ) := add_one_le_exp _
    have h2 : (64:ℝ)^m ≤ exp ((m:ℝ)*64) := by
      rw [Real.exp_nat_mul]
      exact pow_le_pow_left₀ (by norm_num) (by linarith [add_one_le_exp 64]) _
    calc
      _ ≤ exp (m:ℝ) ^ 2 * exp (log (n:ℝ)) * exp ((m:ℝ)*64) *
          exp (-(1/10000)*√(n:ℝ)) := by
        rw [exp_log (by positivity : 0 < (n:ℝ))]
        gcongr
      _ ≤ _ := by
        rw [sq,←exp_add,←exp_add,←exp_add,←exp_add,exp_le_exp]
        linarith [sqrt_nonneg (n:ℝ)]
  · intro g hg k hk
    obtain ⟨hp,_,hgm⟩ := row_mem hg
    exact ArcBessel.shifted hp hgm (by linarith [Nat.cast_nonneg (α:=ℝ) m]) hk

theorem W_full : ∀ᶠ n : ℕ in atTop, ∀ m : ℕ, 10000000*(m:ℝ) ≤ √(n:ℝ) →
    |W m n - full m n| ≤ exp (-(1/20000)*√(n:ℝ)) := by
  filter_upwards [eventually_gt_atTop 0,
    SieveRates.log_gap (by norm_num : (0:ℝ)<1/2) (by norm_num : (0:ℝ)<1/40000)] with n hn hl
  rw [← Real.sqrt_eq_rpow] at hl
  exact fun _ hm => W_full_at hn hl hm

end
end A002956.Correction
