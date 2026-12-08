import A002956.WatsonTaylor

namespace A002956.Watson
open Real MeasureTheory Finset CircleArc
noncomputable section

theorem poly_moment (g d : ℕ) {x : ℝ} (_hx : 0<x) :
    IntegrableOn (fun s => gauss s * poly g (d+1) (s^2/(2*x))) (Set.Ioi (0:ℝ)) ∧
    (∫ s in Set.Ioi (0:ℝ), gauss s * poly g (d+1) (s^2/(2*x))) = series g d x := by
  let f (h : ℕ) (s : ℝ) := localCoeff g h / (2*x)^h * (gauss s * (s^2)^h)
  have hi (h : ℕ) (_ : h ∈ range (d+1)) :
      Integrable (f h) (volume.restrict (Set.Ioi (0:ℝ))) :=
    Integrable.const_mul (moment h).1 _
  have he : (fun s => gauss s * poly g (d+1) (s^2/(2*x))) =
      (fun s => ∑ h ∈ range (d+1), f h s) := by
    funext s
    rw [poly,mul_sum]
    apply sum_congr rfl
    intro j _
    rw [div_pow]
    unfold f
    ring
  rw [he]
  refine ⟨integrable_finset_sum _ hi,?_⟩
  rw [integral_finset_sum _ hi,series]
  apply sum_congr rfl
  intro j _
  unfold f
  rw [integral_const_mul,(moment j).2,coefficient,mul_pow]
  ring

/-- Uniform Watson estimate for the central arc. The endpoint θ=π/2
corresponds to s²=x, where the Taylor estimate includes the discarded tail. -/
theorem remainder (g d : ℕ) :
    ∃ C : ℝ, 0≤C ∧ ∀ x : ℝ, 0<x →
      |normalized g x - series g d x| ≤ C / x^(d+1) := by
  obtain ⟨C,hc,he⟩ := taylor g (d+1)
  let k := d+1
  have hm := mom_pos k
  refine ⟨C*mom k/2^k,by positivity,?_⟩
  intro x hx
  have h1 : Integrable (fun s => gauss s * cut g (s^2/(2*x)))
      (volume.restrict (Set.Ioi (0:ℝ))) := (representation g hx).1
  have h2 : Integrable (fun s => gauss s * poly g (d+1) (s^2/(2*x)))
      (volume.restrict (Set.Ioi (0:ℝ))) := (poly_moment g d hx).1
  have h3 : Integrable (fun s => gauss s * (s^2)^k)
      (volume.restrict (Set.Ioi (0:ℝ))) := (moment k).1
  rw [(representation g hx).2,← (poly_moment g d hx).2,← integral_sub h1 h2]
  apply abs_integral_le_integral_abs.trans
  calc
    _ ≤ ∫ s in Set.Ioi (0:ℝ), C/(2*x)^k * (gauss s * (s^2)^k) := by
      apply setIntegral_mono_on ((h1.sub h2).abs) (h3.const_mul _) measurableSet_Ioi
      intro s _
      have hd := gauss_pos s
      change |gauss s * cut g (s^2/(2*x)) - gauss s * poly g (d+1) (s^2/(2*x))| ≤ _
      rw [←mul_sub,abs_mul,abs_of_pos hd]
      apply (mul_le_mul_of_nonneg_left (he (s^2/(2*x)) (by positivity)) hd.le).trans_eq
      rw [div_pow]
      unfold k
      ring
    _ = _ := by rw [integral_const_mul,(moment k).2,mul_pow]; unfold k; ring

end
end A002956.Watson
