import A002956.CoefficientTilt
import A002956.CoefficientFixed
import A002956.LargePairOne

namespace A002956.Euler
open Finset Real LiftedParts Descent Elementary Filter Asymptotics
noncomputable section

/-- A single analytic input for the ordinary partitions suffices to bound
every fixed number of colors, including those beyond the table. -/
theorem growth (tr : Truncation) : Growth c := by
  obtain ⟨C,hC,h⟩ := one_color tr
  refine ⟨c_pos.le,?_,tilt_upper hC h⟩
  obtain ⟨l,_,hl,_,hb⟩ := ordinary tr
  refine ⟨1/l,by positivity,?_⟩
  filter_upwards [hb] with m hm
  rw [mul_assoc,one_div,← div_eq_inv_mul,le_div_iff₀ hl]
  rw [mul_comm _ l,mul_comm (m:ℝ) _]
  exact hm.1

end
end A002956.Euler
