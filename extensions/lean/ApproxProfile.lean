import Floor
import Unconditional

/-! # A reference profile for the scaled remainder

The profile uses the next k periodic coefficients and the same secondary
term at every order. The scaled approximation error is exactly the
corrected error at order s+k divided by the kth power of the input scale.
-/

namespace A002956.Joint
noncomputable section
open Real ArithmeticLaw PolarEnvelope

/-- The fixed secondary contribution at a proportional depth. -/
def reference (δ : ℝ) (n : ℕ) : ℝ := Correction.secondary ⌊δ * R n⌋₊ n

/-- Every sufficiently small positive proportional depth works simultaneously
for all inputs and orders. The resulting correction is nonnegative everywhere. -/
theorem reference_bounds :
    ∃ u : ℝ, 0 < u ∧ ∀ δ : ℝ, 0 < δ → δ ≤ u →
      ∃ C : ℝ, 0 < C ∧ (∀ n, 0 ≤ reference δ n) ∧
        ∀ m : ℕ, 0 < m → ∀ n, |Z m n - X n ^ m * reference δ n| ≤ (C * √(m:ℝ))^m := by
  obtain ⟨u,K,hu,_,h⟩ := analytic_inputs_uniform
  refine ⟨min u (1/2), by positivity, fun δ hd hd' => ?_⟩
  obtain ⟨hdu,hd2⟩ := le_min_iff.mp hd'
  obtain ⟨C,hC,hcorr⟩ := (h δ hd hdu).corrected
  let t := fun n => ⌊δ * R n⌋₊
  have hcap (n : ℕ) : (t n : ℝ) ≤ R n / 2 := by
    have hr : 0 ≤ R n := sqrt_nonneg _
    exact (Nat.floor_le (mul_nonneg hd.le hr)).trans
      ((mul_le_mul_of_nonneg_right hd2 hr).trans_eq (by ring))
  refine ⟨C,hC,?_,?_⟩
  · intro n
    apply Correction.secondary_nonneg
    have hp := pow_le_pow_left₀ (Nat.cast_nonneg _) (hcap n) 2
    have hr : (R n)^2 = (n:ℝ) := sq_sqrt (Nat.cast_nonneg _)
    have : 2 * (t n : ℝ)^2 ≤ (n:ℝ) := by nlinarith [sq_nonneg (t n : ℝ)]
    exact_mod_cast this
  intro m hm n
  have hr : 0 ≤ R n := sqrt_nonneg _
  have ht : (t n : ℝ) ≤ R n := (hcap n).trans (by linarith)
  have he : reference δ n = secondary (rowsAt t) n := (secondary_eq (t := t) ht).symm
  have hx : 0 ≤ X n ^ m := pow_nonneg (sqrt_nonneg _) _
  rw [Z, he, ← mul_sub, abs_mul, abs_of_nonneg hx]
  by_cases hn : n = 0
  · rw [hn,X,Nat.cast_zero,sqrt_zero,sqrt_zero,zero_pow hm.ne',zero_mul]
    positivity
  have hn' := Nat.pos_of_ne_zero hn
  have hm' : X n * (C * √((m:ℝ) / R n)) = C * √(m:ℝ) := by
    rw [X,R,sqrt_div (by positivity)]
    have : 0 < √(√(n:ℝ)) := by positivity
    field_simp
  exact (mul_le_mul_of_nonneg_left (hcorr.error m n hm hn') hx).trans_eq
    (by rw [← mul_pow,hm'])

/-- A coefficient block plus a single fixed secondary term. -/
def approxProfile (S : ℕ → ℝ) (s k n : ℕ) : ℝ :=
  X n ^ s * S n + ∑ j ∈ Finset.range k, Power.C Minimax.A002956Result.rows (s+j) n / X n ^ j

private theorem block_remainder (s k : ℕ) {n : ℕ} (hn : 0 < n) :
    (Z s n - ∑ j ∈ Finset.range k, Power.C Minimax.A002956Result.rows (s+j) n / X n ^ j)
      * X n ^ k = Z (s+k) n := by
  have hx : X n ≠ 0 := by unfold X; positivity
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, pow_succ, ← mul_assoc, ← sub_sub, sub_mul, ih,
      div_mul_cancel₀ _ (pow_ne_zero k hx), Nat.add_succ, Z_step _ hn]

theorem approxProfile_identity (S : ℕ → ℝ) (s k : ℕ) {n : ℕ} (hn : 0 < n) :
    Z s n - approxProfile S s k n = (Z (s+k) n - X n ^ (s+k) * S n) / X n ^ k := by
  have hx : X n ≠ 0 := by unfold X; positivity
  rw [eq_div_iff (pow_ne_zero k hx), approxProfile, add_comm (X n ^ s * S n), ← sub_sub,
    sub_mul, block_remainder s k hn, pow_add]
  ring

variable {S : ℕ → ℝ} {C : ℝ}
  (hz : ∀ m : ℕ, 0 < m → ∀ n, |Z m n - X n ^ m * S n| ≤ (C * √(m:ℝ))^m)
include hz

theorem approxProfile_error {s : ℕ} (hs : 0 < s) (k : ℕ) {n : ℕ} (hn : 0 < n) :
    |Z s n - approxProfile S s k n| ≤ (C * √((s+k:ℕ):ℝ))^(s+k) / X n ^ k := by
  have hx : 0 < X n ^ k := by unfold X; positivity
  rw [approxProfile_identity S s k hn,abs_div,abs_of_pos hx]
  exact div_le_div_of_nonneg_right (hz _ (by omega) n) hx.le

theorem approxProfile_double {s n : ℕ} (hs : 0 < s) (hn : 0 < n) :
    |Z s n - approxProfile S s s n| ≤ (C * √((2*s:ℕ):ℝ))^(2*s) / X n ^ s := by
  simpa only [two_mul] using approxProfile_error hz hs s hn

end
end A002956.Joint
