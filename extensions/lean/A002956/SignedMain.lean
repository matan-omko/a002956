import A002956.SignedLocal

namespace A002956.Power
open Filter Topology Asymptotics Finset Deep.Unsum
noncomputable section

private theorem scale_term (b : Bool) {g : ℕ} (hg : 0<g) (d : ℕ) :
    factor g * signedLocalTerm b g d * (Real.sqrt g)^d = signedTerm b g d := by
  have hs : (speed g/2)^d * (Real.sqrt g)^d = (Elementary.c*g/2)^d := by
    rw [←mul_pow,speed,mul_div_right_comm,mul_assoc,← sq,Real.sq_sqrt (Nat.cast_nonneg g)]
    congr 1
    ring
  have hw : Watson.coefficient g d / speed g ^ d * (Real.sqrt g)^d =
      Watson.coefficient g d / Elementary.c^d := by
    rw [speed,mul_pow,← div_div,div_mul_cancel₀ _ (by positivity)]
  unfold signedLocalTerm signedTerm signedFactor
  split
  · linear_combination
      factor g * (Deep.coeff g d:ℝ) * Leading.amplitude g * hs +
      factor g * (Deep.coeff g 0:ℝ) * Leading.amplitude g * hw
  · linear_combination factor g * (Deep.coeff g d:ℝ) * Leading.amplitude g * hs

private theorem fit_sub {f u a v : ℕ → ℝ} {d : ℕ} (hf : Fit f a d) (hu : Fit u v d) :
    Fit (fun q => f q - u q) (fun j => a j - v j) d := by
  unfold Fit at *
  apply (hf.sub hu).congr_left
  intro q
  simp only [sub_mul,sum_sub_distrib]
  ring

/-- The first omitted diagonal is the signed error profile for either
approximation, up to an error one further quarter power smaller. -/
theorem signed_main (b : Bool) (K : ℕ) :
    (fun n => normalized n - signedApprox b K n / Leading.main n -
      signedProfile b K n * x n^(K+1)) =O[atTop] (fun n => x n^(K+2)) := by
  obtain ⟨a,ha⟩ := exists_local
  have hp : signedSource b K = partitionPart ∨ signedSource b K = Deep.elementary (K+1) := by
    cases b <;> simp [signedSource]
  obtain ⟨v,hv,he⟩ := probe_fit K _ hp
  rw [signedApprox_eq]
  apply (ha.probe_term K _ hp he).congr_left
  intro n
  suffices C a (K+1) n - C v (K+1) n = signedProfile b K n by rw [this]
  rw [C,C,signedProfile,←sum_sub_distrib]
  apply sum_congr rfl
  intro g hg
  obtain ⟨gp,gu⟩ := mem_Icc.mp hg
  rw [←sub_mul,weight,weight,signedCoeff]
  by_cases he : (K+2-g)%2=0
  · simp only [if_pos he,amplitude,←sub_mul,←mul_sub]
    have hcoef : a g ((K+2-g)/2) - v g ((K+2-g)/2) = signedLocalTerm b g ((K+2-g)/2) := by
      generalize hd : (K+2-g)/2 = d
      cases d with
      | zero =>
        rw [(hv g).1 (by omega),local_constant gp (ha g gp)]
        simp [signedLocalTerm]
      | succ j =>
        have hj : g+2*(j+1)=K+2 := by omega
        have hv' := (hv g).2 (mem_Icc.mpr ⟨gp,by omega⟩)
        rw [hd] at hv'
        exact ((fit_sub (ha g gp (j+1)) hv').at_order (local_signed_limit b gp hj)).2
    rw [hcoef,scale_term b gp]
  · simp [he]

end
end A002956.Power
