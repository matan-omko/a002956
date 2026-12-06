import A002956.CircleMinorAngle
import A002956.CircleProd

namespace A002956.Circle
noncomputable section

theorem minor_power (z : ℂ) (j : ℕ) :
    Complex.exp (-((j:ℂ)+1) * z) = Complex.exp (-z)^(j+1) := by
  rw [← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

/-- Minor-arc decay of Euler's partition product, uniform up to both ends
of the period. The constant comes from the first harmonic alone. -/
theorem minor_arc {t θ : ℝ} (ht : 0<t) (hs : t≤1/2) (hl : t≤|θ|) (hu : |θ|≤Real.pi) :
    ‖P ((t:ℂ)+θ*Complex.I)‖ ≤ ‖P (t:ℂ)‖ * Real.exp (-(1:ℝ)/(105*t)) := by
  let z : ℂ := t+θ*Complex.I
  let q := Complex.exp (-z)
  have hz : z.re=t := by simp [z]
  have hr : ‖q‖=Real.exp (-t) := by simp [q,Complex.norm_exp,hz]
  have hq : ‖q‖<1 := hr.trans_lt (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr ht))
  have he : q.re=‖q‖*Real.cos θ := by
    rw [hr]
    simp [q,z,Complex.exp_re]
  have hreal : Complex.exp (-(t:ℂ)) = (‖q‖:ℂ) := by
    rw [hr,Complex.ofReal_exp,Complex.ofReal_neg]
  have h1 := multipliable_P (z:=z) (by rwa [hz])
  have h2 := multipliable_P (z:=(t:ℂ)) (by simpa using ht)
  change ‖P z‖ ≤ _
  unfold P
  simp only [minor_power,hreal] at h1 h2 ⊢
  apply (product_gap hq h1 h2).trans
  exact mul_le_mul_of_nonneg_left
    (Real.exp_monotone (angular_exponent ht hs hl hu hr he)) (norm_nonneg _)

theorem minor_arc_pow {t θ : ℝ} (ht : 0<t) (hs : t≤1/2) (hl : t≤|θ|)
    (hu : |θ|≤Real.pi) (g : ℕ) :
    ‖P ((t:ℂ)+θ*Complex.I)^g‖ ≤ ‖P (t:ℂ)‖^g * Real.exp (-(g:ℝ)/(105*t)) := by
  rw [norm_pow]
  apply (pow_le_pow_left₀ (norm_nonneg _) (minor_arc ht hs hl hu) g).trans_eq
  rw [mul_pow,← Real.exp_nat_mul]
  congr 2
  ring

end
end A002956.Circle
