import A002956.Average
import A002956.Coefficient

namespace A002956.DeepBalance
open Filter Asymptotics Descent
noncomputable section

/-- Pull a fixed-color estimate back to the multiples of g, allowing
one power of the local argument for the totient weight. -/
theorem weight {g k : ℕ} {f : ℕ → ℝ} (hg : 0<g)
    (h : f =O[atTop] (fun q : ℕ => Z (g*q)/(q:ℝ)^(k+1))) :
    (fun n : ℕ => if g∣n then ((n/g).totient:ℝ)*f (n/g) else 0) =O[atTop]
      (fun n : ℕ => Z n/(n:ℝ)^k) := by
  obtain ⟨C,hC⟩ := isBigO_iff.mp h
  obtain ⟨N,hN⟩ := eventually_atTop.mp hC
  apply isBigO_iff.mpr
  refine ⟨(g:ℝ)^k*|C|, eventually_atTop.mpr ⟨g*(N+1),?_⟩⟩
  intro n hn
  split
  next hd =>
    obtain ⟨q,rfl⟩ := hd
    have hq := Nat.le_of_mul_le_mul_left hn hg
    have qp : (0:ℝ)<q := by exact_mod_cast (show 0<q by omega)
    have gp : (0:ℝ)<g := by exact_mod_cast hg
    have hp := zpos (g*q)
    have ht : (q.totient:ℝ)≤q := by exact_mod_cast Nat.totient_le q
    have hb := (hN q (by omega)).trans (mul_le_mul_of_nonneg_right (le_abs_self C) (norm_nonneg _))
    rw [Nat.mul_div_cancel_left _ hg,norm_mul,Real.norm_natCast]
    apply (mul_le_mul ht hb (norm_nonneg _) qp.le).trans_eq
    rw [Real.norm_of_nonneg (by positivity),Real.norm_of_nonneg (by positivity),
      Nat.cast_mul,mul_pow,pow_succ]
    field_simp
    ring
  next =>
    rw [norm_zero]
    positivity

end
end A002956.DeepBalance

namespace A002956.DeepBalance
open Filter Asymptotics Descent LiftedParts Elementary
noncomputable section

/-- Increasing the partition argument by O(√q) increases the elementary
exponential majorant by at most a constant depending on the fixed data. -/
theorem window_bound {g q r : ℕ} {A : ℝ} (hg : 0<g) (ha : 0≤A)
    (hr : (r:ℝ)≤q+A*Real.sqrt q) :
    partitionPart g r ≤ Real.exp (c*Real.sqrt g*A)*Z (g*q) := by
  apply (Euler.coefficient_simple hg r).trans
  have hs : Real.sqrt r ≤ Real.sqrt q+A := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity,?_⟩
    nlinarith [Real.sq_sqrt (Nat.cast_nonneg (α:=ℝ) q),mul_nonneg ha (Real.sqrt_nonneg (q:ℝ))]
  unfold Z
  rw [← Real.exp_add,Real.exp_le_exp,Nat.cast_mul,Nat.cast_mul,
    Real.sqrt_mul (by positivity),Real.sqrt_mul (by positivity)]
  have hc := c_pos
  nlinarith [mul_le_mul_of_nonneg_left hs (show 0≤c*Real.sqrt g by positivity)]

/-- Each of the 2k independent pairs gains a factor q^(-1/2). The
packet costs still fit into a fixed window of width O(√q). -/
theorem local_estimate {g : ℕ} (hg : 0<g) (b k : ℕ) :
    (fun q => Balance.error g b q) =O[atTop] (fun q : ℕ => Z (g*q)/(q:ℝ)^k) := by
  let d := Balance.spanCost g b (2*k)
  let A : ℝ := (b:ℝ) + d
  apply isBigO_iff.mpr
  refine ⟨(Nat.card (Balance.Ledger g b):ℝ) * Real.exp (c*Real.sqrt g*A),?_⟩
  filter_upwards [eventually_gt_atTop (2*(b+2*k+1))] with q hq
  have hp : (0:ℝ)<q := by exact_mod_cast (show 0<q by omega)
  have hz := zpos (g*q)
  have hs : (Nat.sqrt q:ℝ) ≤ Real.sqrt q :=
    Real.le_sqrt_of_sq_le (by exact_mod_cast Nat.sqrt_le' q)
  have h1 : 1 ≤ Real.sqrt q := Real.one_le_sqrt.mpr (by exact_mod_cast (show 1≤q by omega))
  have hr : ((q+b+Nat.sqrt q*d:ℕ):ℝ)≤q+A*Real.sqrt q := by
    unfold A
    push_cast
    nlinarith [mul_le_mul_of_nonneg_left h1 (show (0:ℝ)≤b by positivity),
      mul_le_mul_of_nonneg_right hs (show (0:ℝ)≤d by positivity)]
  have hw := window_bound hg (show 0≤A by unfold A; positivity) hr
  have hf := Balance.balance_bound (q:=q) (r:=2*k) (b:=b) hg hq (Nat.sqrt q)
  have hsqrt := sqrt_factor q (2*k)
  rw [show ((2*k:ℕ):ℝ)/2=(k:ℝ) by push_cast; ring, Real.rpow_natCast] at hsqrt
  rw [Real.norm_eq_abs,Real.norm_of_nonneg (by positivity),← mul_div_assoc,
    le_div_iff₀ (by positivity),mul_assoc]
  exact ((mul_le_mul_of_nonneg_left hsqrt (abs_nonneg (Balance.error g b q))).trans hf).trans
    (mul_le_mul_of_nonneg_left hw (by positivity))

theorem weighted {g : ℕ} (hg : 0<g) (b k : ℕ) :
    Balance.term g b =O[atTop] (fun n : ℕ => Z n/(n:ℝ)^k) :=
  weight hg (local_estimate hg b (k+1))

end
end A002956.DeepBalance
