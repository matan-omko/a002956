import SharpDisk
import DiskDiff

namespace A002956.Power.Gevrey

/-- Normalized local Bessel expansion in the small parameter. -/
noncomputable def blend (g d : ℕ) (z : ℂ) :=
  ∑ i ∈ Finset.range (d+1),
    ((Deep.coeff g i : ℝ) : ℂ) * diff (fun v => germ g d v z) i 0

end A002956.Power.Gevrey
