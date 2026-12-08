import SharpBound
import SharpTail

/-! The disk germ evaluated at any shifted integer, on either side of the centre. -/
namespace A002956.Power.Gevrey
open Elementary Real Descent Finset
noncomputable section

variable {g q t : ℕ} {s : ℝ}

theorem signed_radicand (hq : 0 < q) (he : (t:ℝ) = q+s) (g : ℕ) :
    radicand g s ((1/√(q:ℝ):ℝ):ℂ) = ((T g t / q:ℝ):ℂ) := by
  have hp : 0 < (q:ℝ) := by positivity
  have h : 24+(24*s-(g:ℝ))*(1/√(q:ℝ))^2 = T g t / q := by
    rw [T,he,div_pow,Real.sq_sqrt hp.le]
    field_simp
    ring
  rw [← h]
  unfold radicand shift
  push_cast
  rfl

theorem signed_X (hq : 0 < q) (g t : ℕ) :
    X g t = H g * √(T g t / q) * √(q:ℝ) := by
  have hp : 0 < (q:ℝ) := by positivity
  rw [mul_assoc,← Real.sqrt_mul' _ hp.le,div_mul_cancel₀ _ hp.ne',
    X,H,Real.sqrt_mul (Nat.cast_nonneg g)]
  ring

private theorem signed_jump (hg : 0 < g) (hq : 0 < q) (ht : g ≤ t) (he : (t:ℝ) = q+s) :
    H g * (24*s-g)*(1/√(q:ℝ)) / (√(T g t/q)+√24) =
      X g t - c*√(g*q:ℕ) := by
  have hp : 0 < (q:ℝ) := by positivity
  have ht' : 0 < T g t := by
    unfold T
    linarith [show (g:ℝ) ≤ t by exact_mod_cast ht,show (0:ℝ)<g by positivity]
  let u := √(T g t/q)
  let v := √24
  have hu : 0 ≤ u := Real.sqrt_nonneg _
  have hv : 0 < v := by unfold v; positivity
  have hc : c*√(g*q:ℕ) = H g*v*√(q:ℝ) := by
    rw [c,H,Nat.cast_mul,Real.sqrt_mul (Nat.cast_nonneg g)]
    unfold v
    ring
  have hh : (u-v)*(u+v) = (24*s-g)*(1/√(q:ℝ))^2 := by
    rw [mul_comm,← sq_sub_sq]
    unfold u v
    rw [Real.sq_sqrt (by positivity),Real.sq_sqrt (by norm_num : (0:ℝ)≤24),T,he,div_pow,
      Real.sq_sqrt hp.le]
    field_simp
    ring
  rw [signed_X hq,hc]
  change H g * (24*s-g)*(1/√(q:ℝ))/(u+v) = H g*u*√(q:ℝ) - H g*v*√(q:ℝ)
  rw [div_eq_iff (by positivity : u+v≠0)]
  calc
    _ = H g * √(q:ℝ) * ((24*s-g)*(1/√(q:ℝ))^2) := by
      field_simp
      linear_combination -(H g * (24*s-g)) * Real.sq_sqrt hp.le
    _ = _ := by rw [←hh]; ring

private theorem signed_scale (hg : 0 < g) (hq : 0 < q) (ht : g ≤ t) :
    prefactor g q * Polar.scale g t =
      lead g * (1/(T g t/q))^B g * exp (X g t - c*√(g*q:ℕ)) := by
  have gp : (0:ℝ)<g := by positivity
  have qp : (0:ℝ)<q := by positivity
  have ht' : 0<T g t := by
    unfold T
    linarith [show (g:ℝ)≤t by exact_mod_cast ht]
  have hpow : √(2*π*X g t) = √(2*π*H g) * T g t ^ (1/4:ℝ) := by
    rw [show X g t = H g * √(T g t) by
          unfold X H; rw [Real.sqrt_mul gp.le]; ring,← mul_assoc,
          Real.sqrt_mul (show 0≤2*π*H g by unfold H; positivity)]
    congr 1
    rw [Real.sqrt_eq_rpow,Real.sqrt_eq_rpow,← Real.rpow_mul ht'.le]
    norm_num
  have hb : T g t ^ B g = T g t ^ A g * T g t ^ (1/4:ℝ) := by
    rw [show B g = A g+1/4 by unfold B A colorOrder; ring, Real.rpow_add ht']
  rw [prefactor,Real.exp_sub,one_div,inv_div,Polar.scale,hpow,lead,
    Real.div_rpow gp.le ht'.le,Real.div_rpow qp.le ht'.le,hb,Z,B]
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring

theorem signed_germ (hg : 0 < g) (hq : 0 < q) (ht : g ≤ t) (he : (t:ℝ) = q+s) (d : ℕ) :
    (germ g d s ((1/√(q:ℝ):ℝ):ℂ)).re = prefactor g q * Deep.basis g d t := by
  let x := 1/√(q:ℝ)
  have hr : 0 ≤ T g t / q := by
    apply div_nonneg _ (Nat.cast_nonneg _)
    unfold T
    linarith [show (g:ℝ)≤t by exact_mod_cast ht, Nat.cast_nonneg (α:=ℝ) g]
  have hrad := signed_radicand hq he g
  have hs : root g s x = (√(T g t/q):ℂ) := by
    rw [root,hrad,Real.sqrt_eq_rpow,Complex.ofReal_cpow hr]
  have hw : (radicand g s x)^((-(B g):ℝ):ℂ) = ((1/(T g t/q))^B g:ℝ) := by
    rw [hrad,← Complex.ofReal_cpow hr,Real.rpow_neg hr,one_div,Real.inv_rpow hr]
  have hj : jump g s x = ((X g t - c*√(g*q:ℕ):ℝ):ℂ) := by
    rw [← signed_jump hg hq ht he]
    rw [jump,hs]
    simp [shift,x]
  have ha : arg g s x = (((X g t)⁻¹:ℝ):ℂ) := by
    rw [arg,hs,signed_X hq]
    simp [x, div_eq_mul_inv, mul_inv_rev]
  have hc : germ g d s x = ((prefactor g q * Deep.basis g d t:ℝ):ℂ) := by
    rw [Deep.basis,← mul_assoc,signed_scale hg hq ht,Watson.series]
    simp only [germ,hw,hj,ha,Complex.ofReal_mul,Complex.ofReal_exp,
      Complex.ofReal_sum,Complex.ofReal_pow,Complex.ofReal_inv,div_eq_mul_inv,inv_pow]
  rw [hc,Complex.ofReal_re]

end
end A002956.Power.Gevrey
