import A002956.PartitionScale

namespace A002956.CircleArc
open Real
noncomputable section

/-- Positive half of the central saddle arc, scaled to leading term one. -/
def normalized (g : ℕ) (x : ℝ) :=
  Real.sqrt (2*π*x) * Real.exp (-x) / π *
    (∫ θ in (0:ℝ)..π/2, Real.exp (x * Real.cos θ) * Real.cos (Polar.orderI g * θ))

end
end A002956.CircleArc
