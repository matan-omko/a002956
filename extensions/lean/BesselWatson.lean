import GammaExpansion
import WatsonGamma
import A002956.PartitionScale

/-! # Uniform Watson expansion of the actual principal Bessel term

The left side is the positive series used in Correction.principal.
The scale and Watson series on the right are those of Deep.basis.
-/
open Real Finset
noncomputable section
namespace A002956.PositiveStencil

theorem normalizedI_watson {g : ℕ} {a x z : ℝ} (ha : 0 ≤ a) (hx : 0 ≤ x)
    (hz : 0 < z) (hze : z^2=4*a*x) (d : ℕ) :
    |normalizedI (order g) a x z - Watson.series g d z| ≤
      (1+exp (order g-1/2+((d+1:ℕ):ℝ))) *
        ((order g-1/2+((d+1:ℕ):ℝ)) / z)^(d+1) := by
  have hv : 1/2 ≤ order g := by unfold order; linarith [Nat.cast_nonneg (α:=ℝ) g]
  have h := normalizedI_expansion hv ha hx hz hze (Nat.succ_pos d)
  simp_rw [gamma_watson] at h
  apply h.trans
  rw [div_pow,mul_div_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply div_le_div_of_nonneg_right _ (by positivity)
  have he := moment_majorant (by linarith : 0 < order g+1/2) (d+1)
  rw [show order g+1/2-1=order g-1/2 by ring] at he
  exact he

open Elementary in
theorem bessel_principal_eq {g m : ℕ} (hg : 0 < g) (hm : g ≤ m) :
    bessel g 0 1 ((m:ℝ)-g/24) = Polar.scale g m *
      normalizedI (order g) (base g 0) ((m:ℝ)-g/24) (X g m) := by
  have gp : 0 < (g:ℝ) := by exact_mod_cast hg
  have ht : 0 < T g m := by unfold T; linarith [show (g:ℝ) ≤ m by exact_mod_cast hm]
  have hz : 0 < X g m := by unfold X; positivity
  have hroot : √((g:ℝ)/T g m) * (X g m/2) = 2*π*mass g 0 := by
    rw [X,show π*√((g:ℝ)*T g m)/6/2=√((g:ℝ)*T g m)*(π/12) by ring,← mul_assoc,
       ← sqrt_mul (by positivity),show ((g:ℝ)/T g m)*(g*T g m)=(g:ℝ)^2 by field_simp; ring,
       sqrt_sq gp.le,mass,Nat.cast_zero]
    ring
  have he : ((g:ℝ)/T g m)^A g * (X g m/2)^order g = (2*π*mass g 0)^order g := by
    rw [show A g = 1/2*order g by unfold A order; ring,rpow_mul (by positivity),
      ← sqrt_eq_rpow,← mul_rpow (by positivity) (by positivity),hroot]
  have hq : 0 < √(2*π*X g m) := by positivity
  have hG := Gamma_pos_of_pos (show 0 < order g+1 by unfold order; positivity)
  rw [bessel,scale,Nat.cast_one,← he,Polar.scale,normalizedI,exp_neg]
  generalize ((g:ℝ)/T g m)^A g = u
  generalize (X g m/2)^order g = v
  have hE := exp_pos (X g m)
  generalize exp (X g m) = e at *
  generalize √(2*π*X g m) = s at *
  field_simp
  ring

open Elementary in
theorem bessel_watson {g m : ℕ} (hg : 0 < g) (hm : g ≤ m) (d : ℕ) :
    |bessel g 0 1 ((m:ℝ)-g/24) - Polar.scale g m * Watson.series g d (X g m)| ≤
      Polar.scale g m * ((1+exp (order g-1/2+((d+1:ℕ):ℝ))) *
        ((order g-1/2+((d+1:ℕ):ℝ)) / X g m)^(d+1)) := by
  have gp : 0 < (g:ℝ) := by exact_mod_cast hg
  have ht : 0 < T g m := by unfold T; linarith [show (g:ℝ) ≤ m by exact_mod_cast hm]
  have hx : 0 ≤ (m:ℝ)-g/24 := by unfold T at ht; linarith
  have ha : 0 ≤ base g 0 := by unfold base mass; rw [Nat.cast_zero,sub_zero]; positivity
  have hz : 0 < X g m := by unfold X; positivity
  have hze : X g m ^ 2 = 4*base g 0*((m:ℝ)-g/24) := by
    rw [X,div_pow,mul_pow,sq_sqrt (by positivity),base,mass,Nat.cast_zero,T]
    ring
  have hs : 0 ≤ Polar.scale g m := by unfold Polar.scale; positivity
  rw [bessel_principal_eq hg hm,← mul_sub,abs_mul,abs_of_nonneg hs]
  exact mul_le_mul_of_nonneg_left (normalizedI_watson ha hx hz hze d) hs

end A002956.PositiveStencil
