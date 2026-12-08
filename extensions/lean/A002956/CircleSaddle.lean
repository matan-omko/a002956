import A002956.PartitionScale
import A002956.CircleArcDefs

namespace A002956.Circle
open Elementary Real Filter
noncomputable section

def c (g : ℕ) : ℝ := π^2*g/3

def amp (g : ℕ) (t : ℝ) := (t/(2*π))^((g:ℝ)/2)

def arc (g : ℕ) (x : ℝ) := ∫ θ in (0:ℝ)..π/2,
  Real.exp (x * Real.cos θ) * Real.cos (Polar.orderI g * θ)

structure Saddle (g m : ℕ) (t x : ℝ) : Prop where
  gp : 0<g
  xp : 0<x
  tp : 0<t
  small : t≤1/2
  xb : x= X g m
  tx : t*x = c g
  bal : ((m:ℝ)-g/24)*t = x/2
  scale_eq : Polar.scale g m = t*amp g t*Real.exp x / Real.sqrt (2*π*x)

end
end A002956.Circle
