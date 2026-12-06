import A002956.DistributionAllMean
import A002956.PowerMain

namespace A002956.Power
open Filter Topology Finset DistributionAll
noncomputable section

variable {f : ℕ → ℝ} {c a : ℕ → ℕ → ℝ} {p : ℕ}

/-- The first omitted term, normalized in quarter-powers, approaches
its periodic coefficient pointwise in the residue. -/
theorem Good.omitted_limit (hf : Good f c) (K : ℕ) :
    Tendsto (fun n => (f n - trunc c K n) / x n^(K+1) - c (K+1) n) atTop (𝓝 0) := by
  apply (hf.little (K+1)).tendsto_div_nhds_zero.congr'
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  have hx : 0 < x n := by unfold x; positivity
  have he : trunc c (K+1) n = trunc c K n + c (K+1) n * x n^(K+1) :=
    sum_range_succ _ _
  rw [he,← sub_sub,sub_div,mul_div_cancel_right₀ _ (pow_pos hx _).ne']

theorem Good.distribution (hf : Good f c) (K : ℕ) (hp : 0<p)
    (hper : Function.Periodic (c (K+1)) p) :
    Law (fun n => (f n - trunc c K n) / x n^(K+1)) (c (K+1)) p :=
  law hp hper (hf.omitted_limit K)

/-- Distribution at each order of the expansion of the normalized count. -/
theorem Local.distribution (ha : Local a) (K : ℕ) :
    Law (fun n => (normalized n - trunc (C a) K n) / x n^(K+1))
      (C a (K+1)) (period (K+1)) :=
  ha.good.distribution K (period_pos _) (C_periodic _ _)

/-- The two finite approximation families have periodic residual laws.
The new divisor forces a lower bound on every period of the profile. -/
theorem Local.residual_distribution (ha : Local a) (K : ℕ) (P : ℕ → ℕ → ℝ)
    (hp : P=partitionPart ∨ P=Deep.elementary (K+1)) :
    ∃ R : ℕ → ℝ, Function.Periodic R (period (K+1)) ∧
      (∀ p : ℕ, Function.Periodic R p → (K+2)*rad (K+2) ∣ p) ∧
      Law (fun n => (normalized n - Deep.series (K+1) P n / Leading.main n) /
        x n^(K+1)) R (period (K+1)) := by
  obtain ⟨R,hR,hper,he⟩ := ha.residual_period K P hp
  exact ⟨R,hR,hper,law (period_pos _) hR he⟩

end
end A002956.Power
