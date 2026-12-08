import Balanced

/-!
# Sharp uniform type from two analytic estimates

The first inequality is the scaled two-term upper bound. The second
retains one positive divisor contribution, with a loss of O(U) in
its exponent. Only a fixed band around the optimal divisor is needed.
-/
open Real Filter
open scoped Topology
noncomputable section
namespace A002956.PolarEnvelope
open Balanced

def X (n : ℕ) := √(√(n:ℝ))

def cost (a : ℝ) (n g : ℕ) :=
  (g:ℝ)/2 * log (√(n:ℝ)/g) + a^2 * √(n:ℝ)/g

def Estimates (f : ℕ → ℕ → ℝ) (V : ℕ → ℝ) (a C K c : ℝ) : Prop :=
  (∀ᶠ m in atTop, ∀ n, f m n ≤ (C * √(m:ℝ))^m +
    X n^m * exp (-(a * V n) + K * U (V n))) ∧
  (∀ᶠ n : ℕ in atTop, ∀ m g : ℕ, 1 ≤ m → (m:ℝ) ≤ c * √(n:ℝ) → g ∣ n →
    a * U (V n) ≤ g → (g:ℝ) ≤ 3*a * U (V n) →
    X n^m * exp (-cost a n g - K * U (V n)) ≤ f m n + (C * √(m:ℝ))^m)

theorem sharp_from_divisors {f : ℕ → ℕ → ℝ} {V : ℕ → ℝ} {a C K c : ℝ}
    (ha : 0 < a) (hC : 0 ≤ C) (hc : 0 < c)
    (hv : Tendsto V atTop atTop) (hs : ∀ᶠ n in atTop, U (V n) * V n = √(n:ℝ))
    (hf : ∀ m n, 0 ≤ f m n) (h : Estimates f V a C K c) :
    (∀ᶠ m in atTop, BddAbove (Set.range (f m))) ∧
    Tendsto (fun m => scale m * (maxError f m) ^ ((m:ℝ)⁻¹)) atTop (𝓝 (√(typeSq a))) := by
  let i := input a
  let d (m : ℕ) := (divisor a m:ℝ) / U (V (i m))
  have hi : Tendsto i atTop atTop := input_infty ha
  have hvi := hv.comp hi
  have hd : Tendsto d atTop (𝓝 (2*a)) := balanced_divisor ha hv hs
  have hr := balanced_V ha hv hs
  have hd0 : 0 < 2*a := by positivity
  have hsx : ∀ᶠ n in atTop, 2 * log (V n) * X n ^ 2 = V n ^ 2 := by
    filter_upwards [hs,hv.eventually (eventually_gt_atTop 1)] with n hn hn'
    rw [X, sq_sqrt (by positivity), ← hn,U]
    have hlog := log_pos hn'
    field_simp; ring
  have hl := (tendsto_log_atTop.comp hv).const_mul_atTop zero_lt_two
  let B (n : ℕ) := a - K / (2 * log (V n))
  let D (m : ℕ) := rate a (d m) +
    (K - (d m / 2) * log (d m)) / (2 * log (V (i m)))
  have hb : Tendsto B atTop (𝓝 a) := by
    simpa only [sub_zero] using (tendsto_const_nhds (x := a)).sub (hl.const_div_atTop K)
  have hd' : Tendsto D atTop (𝓝 a) := by
    have ht : Tendsto (fun m => rate a (d m)) atTop (𝓝 (rate a (2*a))) :=
      (hd.div_const 4).add ((tendsto_const_nhds (x:=a^2)).div hd hd0.ne')
    rw [(optimum a hd0).2.mpr rfl] at ht
    have ht' := ((tendsto_const_nhds (x:=K)).sub
      ((hd.div_const 2).mul (hd.log hd0.ne'))).div_atTop (hl.comp hi)
    simpa only [add_zero] using ht.add ht'
  refine uniform_type ha hC (fun n => by unfold X; positivity) hv hsx hb hd' hi hr hf ?_ ?_
  · filter_upwards [h.1] with m hm
    intro n
    convert hm n using 3
    congr 1
    simp only [B,U,div_eq_mul_inv]
    ring
  · have hbig := ((U_infty.comp hvi).atTop_mul_pos (by positivity : 0 < 1/a) hr).const_mul_atTop hc
    filter_upwards [hi.eventually h.2,hi.eventually hs,hvi.eventually (eventually_gt_atTop 1),
      hd.eventually_const_lt (by linarith : a < 2*a),
      hd.eventually_lt_const (by linarith : 2*a < 3*a),eventually_gt_atTop 0,
      hbig.eventually (eventually_ge_atTop 1)] with m hm hn hv' h₁ h₂ hm0 hbig'
    have hv1 : 1 < V (i m) := hv'
    have hu := U_pos hv1
    have hv0 : 0 < V (i m) := by linarith
    have hm' : (m:ℝ) ≤ c * √(i m:ℝ) := by
      change 1 ≤ c * (U (V (i m)) * (V (i m) / (m:ℝ))) at hbig'
      rw [← mul_div_assoc,← mul_div_assoc, one_le_div (by positivity : 0 < (m:ℝ)),hn] at hbig'
      exact hbig'
    have he : d m * U (V (i m)) = (divisor a m:ℝ) := div_mul_cancel₀ _ hu.ne'
    have hcost := divisor_cost a hu hv0 (ha.trans h₁) (by
      unfold U; exact mul_div_cancel₀ _ (by have := log_pos hv1; positivity))
    rw [he,hn] at hcost
    have ht := hm m (divisor a m) hm0 hm' (dvd_input a m)
      ((le_div_iff₀ hu).mp h₁.le) ((div_le_iff₀ hu).mp h₂.le)
    rw [cost,hcost] at ht
    convert ht using 3
    simp only [D,U,div_eq_mul_inv]
    ring

end A002956.PolarEnvelope
