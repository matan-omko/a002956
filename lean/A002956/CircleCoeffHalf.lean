import A002956.CircleCoeffSymm
import A002956.CircleProdIntegral

namespace A002956.Circle
noncomputable section

theorem coefficient_half (g m : ℕ) {t : ℝ} (ht : 0<t) :
    (∫ θ : ℝ in (0:ℝ)..Real.pi,
      (Complex.exp ((m:ℂ) * ((t:ℂ) + θ * Complex.I)) * P ((t:ℂ)+θ*Complex.I)^g).re) =
      Real.pi * partitionPart g m :=
  invert_half g m ht (continuous_kernel g m ht) (coefficient_inversion g m ht)

end
end A002956.Circle
