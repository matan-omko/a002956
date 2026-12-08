import A002956.PolarGeometry
import A002956.ShapeScales
import A002956.Conclusion
import A002956.ProfileRowOne
import A002956.KernelHistValues
import A002956.CoefficientRows

namespace A002956
open Filter Topology Asymptotics Elementary Descent Finset

theorem Shape.geometry : ∀ᶠ n in atTop, ∀ [NeZero n], Shape.Geometry n := by
  filter_upwards [Shape.numerics] with n h
  obtain ⟨t,ht⟩ := h
  intro inst
  exact Shape.geometry_of_numerics ht

theorem Shape.classification : ∀ᶠ n in atTop, ∀ [NeZero n],
    StructureAt n (SieveRates.scrap n) (SieveRates.cutoff n) (rounds n) :=
  Shape.structure_of_geometry Shape.geometry

theorem ProfileRow.upper_rows {g : ℕ} (lo : 6≤g) (hi : g≤9) : ProfileRow.Identity g := by
  interval_cases g
  · exact ProfileRow.six KernelCount.hist_six
      (fun _ hq hbig => ProfileRow.one_count (by decide) hq hbig)
  · exact ProfileRow.seven KernelCount.hist_seven
      (fun _ hq hbig => ProfileRow.one_count (by decide) hq hbig)
  · exact ProfileRow.eight KernelCount.eight
  · exact ProfileRow.nine KernelCount.nine

end A002956
