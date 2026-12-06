import A002956.AllColors
import A002956.AllColorsTerms
namespace A002956.Circle
open Filter Elementary
theorem truncation : Elementary.Truncation := by
  intro g hg
  have gp : 0 < g := (Finset.mem_Icc.mp hg).1
  obtain ⟨C,hC,he⟩ := AllColors.partition_estimate gp (degree g)
  refine ⟨C,hC.le,?_⟩
  filter_upwards [he,(X_limit gp).eventually (eventually_gt_atTop (0:ℝ))] with m hm hx
  rw [Watson.nine hg _ hx,← Polar.elementary_eq] at hm
  exact hm
end A002956.Circle
