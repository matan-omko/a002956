import A002956.AllColorsTransfer
import A002956.WatsonDefs

namespace A002956.AllColors
open Elementary Filter Topology Asymptotics
noncomputable section

theorem series_limit (g d : ℕ) : Tendsto (Watson.series g d) atTop (𝓝 1) := by
  have part (h : ℕ) (_ : h ∈ Finset.range (d+1)) :
      Tendsto (fun x : ℝ => Watson.coefficient g h / x^h) atTop
        (𝓝 (if h=0 then 1 else 0)) := by
    by_cases hz : h=0
    · subst h
      simp only [if_pos rfl,Watson.coefficient_zero,pow_zero,div_one]
      exact tendsto_const_nhds
    simp only [if_neg hz]
    exact (tendsto_pow_atTop hz).const_div_atTop _
  simpa [Watson.series] using tendsto_finset_sum _ part

theorem next_term {g : ℕ} (hg : 0<g) (d : ℕ)
    (he : ∃ C : ℝ, 0 < C ∧ ∀ᶠ m : ℕ in atTop,
      |partitionPart g m / Polar.scale g m - Watson.series g (d+1) (X g m)| ≤
        C / (X g m)^(d+1+1)) :
    Tendsto (fun m : ℕ => (X g m)^(d+1) *
      (partitionPart g m / Polar.scale g m - Watson.series g d (X g m)))
      atTop (𝓝 (Watson.coefficient g (d+1))) := by
  obtain ⟨C,hC,he⟩ := he
  apply tendsto_const_nhds.congr_dist
  refine squeeze_zero' (Eventually.of_forall fun m => dist_nonneg) ?_
    ((X_limit hg).const_div_atTop C)
  filter_upwards [he,(X_limit hg).eventually (eventually_gt_atTop (0:ℝ))] with m hm hp
  have hs : Watson.series g (d+1) (X g m) =
      Watson.series g d (X g m) + Watson.coefficient g (d+1) / (X g m)^(d+1) := by
    rw [Watson.series, Finset.sum_range_succ]
    rfl
  rw [dist_comm,Real.dist_eq,show
      X g m^(d+1)*(partitionPart g m/Polar.scale g m - Watson.series g d (X g m)) -
        Watson.coefficient g (d+1) =
      X g m^(d+1)*(partitionPart g m/Polar.scale g m - Watson.series g (d+1) (X g m)) by
        rw [hs,← sub_sub,mul_sub _ (_ - _) (_ / _),mul_div_cancel₀ _ (by positivity)],abs_mul,abs_of_pos
          (pow_pos hp _)]
  exact (mul_le_mul_of_nonneg_left hm (by positivity : 0 ≤ X g m^(d+1))).trans_eq (by
    rw [pow_succ _ (d+1)]
    field_simp; ring)

theorem estimate_bigO {g d : ℕ}
    (h : ∃ C : ℝ, 0<C ∧ ∀ᶠ m : ℕ in atTop,
      |partitionPart g m - Polar.scale g m * Watson.series g d (X g m)| ≤
        C * partitionPart g m / (m:ℝ)^(((d:ℝ)+1)/2)) :
    (fun m => partitionPart g m - Polar.scale g m * Watson.series g d (X g m))
      =O[atTop] (fun m : ℕ => partitionPart g m / (m:ℝ)^(((d:ℝ)+1)/2)) := by
  obtain ⟨C,hC,h⟩ := h
  refine Asymptotics.IsBigO.of_bound C ?_
  filter_upwards [h] with m hm
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (show
    0≤partitionPart g m / (m:ℝ)^(((d:ℝ)+1)/2) by unfold partitionPart; positivity),
    ←mul_div_assoc]
  exact hm

end
end A002956.AllColors
