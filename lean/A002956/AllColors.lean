import A002956.AllColorsSeries
import A002956.Watson

namespace A002956.AllColors
open Elementary Filter Topology Asymptotics
noncomputable section

/-- Arbitrary-depth expansion for every fixed positive number of colors.
The implied constant and threshold may depend on both g and d. -/
theorem normalized_estimate {g : ℕ} (hg : 0 < g) (d : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ m : ℕ in atTop,
      |partitionPart g m / Polar.scale g m - Watson.series g d (X g m)| ≤
        C / (X g m)^(d+1) :=
  transfer hg (d+1) (Watson.series g d) (Watson.remainder g d)

/-- The leading factor alone is asymptotic to the exact partition count. -/
theorem leading_limit {g : ℕ} (hg : 0 < g) :
    Tendsto (fun m : ℕ => partitionPart g m / Polar.scale g m) atTop (𝓝 1) := by
  obtain ⟨C,_,he⟩ := normalized_estimate hg 0
  apply tendsto_const_nhds.congr_dist
  refine squeeze_zero' (Eventually.of_forall fun m => dist_nonneg) ?_
    ((X_limit hg).const_div_atTop C)
  filter_upwards [he] with m hm
  rw [dist_comm,Real.dist_eq]
  simpa [Watson.series,Watson.coefficient_zero] using hm

/-- The first omitted coefficient is the limit of the rescaled error.
This also covers a vanishing coefficient. -/
theorem next_term_limit {g : ℕ} (hg : 0<g) (d : ℕ) :
    Tendsto (fun m : ℕ => (X g m)^(d+1) *
      (partitionPart g m / Polar.scale g m - Watson.series g d (X g m)))
      atTop (𝓝 (Watson.coefficient g (d+1))) :=
  next_term hg d (normalized_estimate hg (d+1))

/-- Relative error of order m^(-(d+1)/2) at every fixed expansion depth. -/
theorem partition_estimate {g : ℕ} (hg : 0<g) (d : ℕ) :
    ∃ C : ℝ, 0<C ∧ ∀ᶠ m : ℕ in atTop,
      |partitionPart g m - Polar.scale g m * Watson.series g d (X g m)| ≤
        C * partitionPart g m / (m:ℝ)^(((d:ℝ)+1)/2) :=
  relative_transfer hg _ (series_limit g d) (normalized_estimate hg d)

theorem partition_bigO {g : ℕ} (hg : 0<g) (d : ℕ) :
    (fun m => partitionPart g m - Polar.scale g m * Watson.series g d (X g m))
      =O[atTop] (fun m : ℕ => partitionPart g m / (m:ℝ)^(((d:ℝ)+1)/2)) :=
  estimate_bigO (partition_estimate hg d)

end
end A002956.AllColors
