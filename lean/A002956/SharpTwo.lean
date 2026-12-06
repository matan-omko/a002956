import A002956.SharpTwoBase
import A002956.AllColorsTerms

namespace A002956.SharpTwo
open Filter Topology Elementary Descent Finset
noncomputable section

theorem fourth : Watson.coefficient 2 4 = 10395/32768 := by
  rw [Watson.coefficient_formula]
  norm_num [term,Nat.factorial,prod_range_succ]

theorem shift (s : ℕ) :
    Tendsto (fun m => weight m * (partitionPart 2 (m+s) - elementaryPart 2 (m+s)))
      atTop (𝓝 L) :=
  shift_of_coeff fourth (Watson.nine (by decide : 2∈rows)) s

/-- At the two-color critical order only the zeroth finite difference
survives. All fixed shifts have the same nonzero leading error. -/
theorem limit :
    Tendsto (fun m : ℕ => (m:ℝ)^2 * ((m:ℝ)^(1/4:ℝ)*m / Descent.Z (2*m)) *
      ((∑ j ∈ range (degree 2+1), Leading.coeff 2 j * delta (partitionPart 2) j m) -
        Leading.value 2 m)) atTop (𝓝 L) :=
  combine shift

end
end A002956.SharpTwo
