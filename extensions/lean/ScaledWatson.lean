import BesselWatson
import SharpBound

/-! # Matching the uniform Watson error with the disk used for the shifted germ -/
open Real Finset
noncomputable section
namespace A002956.PositiveStencil

theorem bessel_watson_scaled {g q t d L : ℕ} (hg : 0 < g) (hq : 0 < q) (ht : g ≤ t)
    (hd : g+2*d ≤ L) (hX : √((g:ℝ)*q) ≤ Elementary.X g t) :
    |bessel g 0 1 ((t:ℝ)-g/24) - Polar.scale g t * Watson.series g d (Elementary.X g t)| ≤
      Polar.scale g t * (18^L * ((1/√(q:ℝ))/Power.Gevrey.radius g L)^(d+1)) := by
  have hL : 0 < L := by omega
  have hL' : (1:ℝ) ≤ L := by exact_mod_cast hL
  have hp : 0 < (g:ℝ) := by positivity
  have hq' : 0 < (q:ℝ) := by positivity
  have hx : 0 < Elementary.X g t := lt_of_lt_of_le (by positivity) hX
  have hT : 0 < Elementary.T g t := by
    unfold Elementary.T; linarith [show (g:ℝ) ≤ t by exact_mod_cast ht]
  have hs : 0 ≤ Polar.scale g t := by unfold Polar.scale; positivity
  let u := order g-1/2+((d+1:ℕ):ℝ)
  have hu : 0 < u := by unfold u order; push_cast; linarith [Nat.cast_nonneg (α:=ℝ) d]
  have hub : u ≤ 2*L := by
    have h : (g:ℝ)+2*d ≤ L := by exact_mod_cast hd
    unfold u order; push_cast; linarith
  have he : 1+exp u ≤ 18^L := by
    calc
      _ ≤ 2 * exp (2*L) := by linarith [exp_le_exp.mpr hub,one_le_exp_iff.mpr hu.le]
      _ ≤ (2:ℝ)^L * 3^(2*L) := by
        apply mul_le_mul (le_self_pow₀ (by norm_num) hL.ne') _ (by positivity) (by positivity)
        exact_mod_cast Power.Gevrey.exp_bound (2*L)
      _ = _ := by rw [pow_mul,← mul_pow]; norm_num
  have he' : u / Elementary.X g t ≤ (1/√(q:ℝ))/Power.Gevrey.radius g L := by
    apply le_trans (div_le_div₀ (by positivity : 0 ≤ 16*(L:ℝ)) (hub.trans (by linarith : 2*(L:ℝ) ≤ 16*L))
      (by positivity : 0 < √((g:ℝ)*q)) hX)
    rw [Power.Gevrey.radius,sqrt_mul hp.le]
    apply le_of_eq
    field_simp; ring
  exact (bessel_watson hg ht d).trans (mul_le_mul_of_nonneg_left (mul_le_mul he
    (pow_le_pow_left₀ (by positivity) he' _) (by positivity) (by positivity)) hs)

end A002956.PositiveStencil
