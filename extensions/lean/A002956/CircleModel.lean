import A002956.CircleProd
import A002956.CircleArcDefs

namespace A002956.Circle
noncomputable section
open Complex

def model (g : ℕ) (x : ℝ) (w : ℂ) :=
  Complex.exp ((g:ℂ)/2 * Complex.log w + (x:ℂ)/2*(w+w⁻¹))

def integrand (g m : ℕ) (t θ : ℝ) :=
  Complex.exp ((m:ℂ) * ((t:ℂ) + θ * Complex.I)) * P ((t:ℂ)+θ*Complex.I)^g

end
end A002956.Circle
