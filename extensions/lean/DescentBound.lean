import Mathlib

/-! Transfer an exponentially accurate corrected expansion at one
depth to all earlier positive depths using only coefficient growth. -/
open Real Finset
noncomputable section
namespace A002956.ArithmeticLaw

def polynomial (C : ℕ → ℝ) (R : ℝ) (m : ℕ) :=
  ∑ k ∈ range m, C k * (Real.sqrt R)⁻¹ ^ k

private def cap (D R : ℝ) (k : ℕ) :=
  D^k * Real.sqrt k.factorial * (Real.sqrt R)⁻¹ ^ k

private theorem half_cap {D R : ℝ} {k : ℕ} (hd : 0 < D) (hr : 0 < R)
    (hs : 4*D^2*((k+1:ℕ):ℝ) ≤ R) :
    2*cap D R (k+1) ≤ cap D R k := by
  have h : 2*D*Real.sqrt (k+1:ℕ) ≤ Real.sqrt R := by
    apply Real.le_sqrt_of_sq_le
    rw [mul_pow, Real.sq_sqrt (by positivity), mul_pow]
    norm_num
    simpa using hs
  have h' : 2*D*Real.sqrt (k+1:ℕ) * (Real.sqrt R)⁻¹ ≤ 1 := by
    rw [← div_eq_mul_inv, div_le_one (by positivity)]
    exact h
  have hp : 0 ≤ cap D R k := by unfold cap; positivity
  apply le_trans _ (mul_le_of_le_one_right hp h')
  unfold cap
  rw [pow_succ, pow_succ, Nat.factorial_succ, Nat.cast_mul, Real.sqrt_mul (by positivity)]
  exact le_of_eq (by ring)

private theorem cap_peak {D R : ℝ} (hd : 0 < D) (hr : 0 < R) (m : ℕ) :
    cap D R m ≤ (D * √((m:ℝ)/R))^m := by
  have h : (m.factorial:ℝ) ≤ (m:ℝ)^m := by exact_mod_cast Nat.factorial_le_pow m
  have ht := Real.sqrt_le_sqrt h
  rw [Real.sqrt_eq_rpow ((m:ℝ)^m), ← Real.rpow_natCast_mul (by positivity),
      mul_comm (m:ℝ), Real.rpow_mul_natCast (by positivity), ← Real.sqrt_eq_rpow] at ht
  rw [Real.sqrt_div (by positivity), div_eq_mul_inv, mul_pow, mul_pow, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ht (by positivity)) (by positivity)

theorem coefficient_descent {C : ℕ → ℝ} {D R : ℝ} {m t : ℕ}
    (hd : 0 < D) (hr : 0 < R) (hm : 0 < m) (hmt : m ≤ t)
    (hs : 4*D^2*(t:ℝ) ≤ R)
    (hc : ∀ k : ℕ, 0 < k → |C k| ≤ D^k * Real.sqrt k.factorial) :
    |polynomial C R t - polynomial C R m| ≤ 2*(D*Real.sqrt (m/R))^m := by
  have hmain : |polynomial C R t - polynomial C R m| + 2*cap D R t ≤ 2*cap D R m := by
    induction t,hmt using Nat.le_induction with
    | base => simp
    | succ t ht ih =>
      have ht' : 4*D^2*(t:ℝ) ≤ R := by
        apply le_trans _ hs
        gcongr; omega
      have hc' : |polynomial C R (t+1) - polynomial C R t| ≤ cap D R t := by
        rw [polynomial, sum_range_succ, polynomial, add_sub_cancel_left, abs_mul,
          abs_of_nonneg (by positivity : 0 ≤ (Real.sqrt R)⁻¹ ^ t)]
        exact mul_le_mul_of_nonneg_right (hc _ (by omega)) (by positivity)
      linarith [abs_sub_le (polynomial C R (t+1)) (polynomial C R t) (polynomial C R m),
        ih ht', half_cap hd hr hs]
  have hp : 0 ≤ cap D R t := by unfold cap; positivity
  linarith [cap_peak hd hr m]

theorem exp_absorbed {R ξ B : ℝ} {m : ℕ} (hr : 0 < R) (hm : 0 < m)
    (hb : 0 < B) (hx : 1 ≤ 2*ξ*B^2) :
    exp (-ξ*R) ≤ (B * √((m:ℝ)/R))^m := by
  have hmp : 0 < (m:ℝ) := by positivity
  have hu : R / ((m:ℝ)*B^2) ≤ 2*ξ*R / m := by
    apply (div_le_div_iff₀ (by positivity) hmp).mpr
    linarith [mul_le_mul_of_nonneg_left hx (by positivity : 0 ≤ R * (m:ℝ))]
  have hl := (Real.log_le_sub_one_of_pos (by positivity : 0 < R / ((m:ℝ)*B^2))).trans
    ((sub_le_self _ zero_le_one).trans hu)
  rw [Real.log_div hr.ne' (by positivity), Real.log_mul hmp.ne' (by positivity), Real.log_pow] at hl
  have he := (le_div_iff₀ hmp).mp hl
  rw [← Real.exp_log (by positivity : 0 < (B * √((m:ℝ)/R))^m), Real.exp_le_exp,
    Real.log_pow, Real.log_mul hb.ne' (by positivity), Real.log_sqrt (by positivity),
    Real.log_div hmp.ne' hr.ne']
  push_cast at he
  linarith

theorem corrected_descent {C : ℕ → ℝ} {D R : ℝ} {m t : ℕ}
    (hd : 0 < D) (hr : 0 < R) (hm : 0 < m) (hmt : m ≤ t)
    (hs : 4*D^2*(t:ℝ) ≤ R)
    (hc : ∀ k : ℕ, 0 < k → |C k| ≤ D^k * Real.sqrt k.factorial)
    {B ξ f S : ℝ} (hb : 0 < B) (hx : 1 ≤ 2*ξ*B^2)
    (he : |f - polynomial C R t - S| ≤ Real.exp (-ξ*R)) :
    |f - polynomial C R m - S| ≤ (3*max D B*Real.sqrt (m/R))^m := by
  have ht := coefficient_descent hd hr hm hmt hs hc
  have hu := he.trans (exp_absorbed hr hm hb hx)
  have hD : (D * √((m:ℝ)/R))^m ≤ (max D B * √((m:ℝ)/R))^m := by
    gcongr; exact le_max_left _ _
  have hB : (B * √((m:ℝ)/R))^m ≤ (max D B * √((m:ℝ)/R))^m := by
    gcongr; exact le_max_right _ _
  rw [mul_assoc (3:ℝ), mul_pow (3:ℝ)]
  have hn : (3:ℝ) ≤ 3^m := le_self_pow₀ (by norm_num) hm.ne'
  apply le_trans _ (mul_le_mul_of_nonneg_right hn (by positivity))
  rw [show f - polynomial C R m - S =
    f - polynomial C R t - S + (polynomial C R t - polynomial C R m) by ring]
  apply (abs_add_le _ _).trans
  linarith

end A002956.ArithmeticLaw
