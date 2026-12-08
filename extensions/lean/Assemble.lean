import SharpRow
import Mathlib.Data.Complex.ExponentialBounds
import GevreyLower

open A002956 A002956.Power Finset Minimax.A002956Result A002956.Elementary
noncomputable section
namespace A002956.Power.Gevrey

private theorem prefRoot {g : ℕ} (hg : 0 < g) :
    Real.sqrt (2 * Real.pi * H g) =
      Real.pi * (g:ℝ) ^ (1/4:ℝ) / Real.sqrt 3 := by
  have hp : 0 < (g:ℝ) := by exact_mod_cast hg
  unfold H
  rw [Real.sqrt_eq_iff_eq_sq (by positivity) (by positivity)]
  rw [div_pow, mul_pow, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3),
    ← Real.rpow_mul_natCast hp.le, show (1/4:ℝ)*(2:ℕ) = (1/2:ℝ) by norm_num,
    ← Real.sqrt_eq_rpow]
  ring

theorem prefactor {g : ℕ} (hg : 0 < g) :
    |factor g| * |lead g| = 24 * (g:ℝ)^((g:ℝ)/2) * g := by
  have hp : 0 < (g:ℝ) := by exact_mod_cast hg
  have he : (g:ℝ)^(colorOrder g+1) * (g:ℝ)^(A g) =
      (g:ℝ)^((g:ℝ)/2) * (g:ℝ)^(1/4:ℝ) * g := by
    rw [← Real.rpow_add hp, ← Real.rpow_add hp, ← Real.rpow_add_one hp.ne']
    congr 1
    unfold colorOrder A
    ring
  rw [← abs_mul, factor, lead, prefRoot hg, Leading.K, abs_of_pos (by positivity)]
  have ht := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)
  field_simp
  linear_combination
    8 * Real.pi * (g:ℝ)^(colorOrder g+1) * (g:ℝ)^(A g) * ht
      + 24 * Real.pi * he

private theorem envelope {k : ℕ} (hk : 0 < k) :
    (Real.sqrt ((k+1:ℕ):ℝ))^(k+3) ≤ 9^k * Real.sqrt k.factorial := by
  have hL : (((k+1:ℕ):ℝ)) ≤ 2^k := by exact_mod_cast (Nat.lt_two_pow_self (n:=k))
  have hp : ((k+1:ℕ):ℝ)^k ≤ 9^k * k.factorial := by
    apply (div_le_iff₀ (by positivity : (0:ℝ) < k.factorial)).mp
    apply (Real.pow_div_factorial_le_exp _ (by positivity) _).trans
    rw [← mul_one ((k+1:ℕ):ℝ), Real.exp_nat_mul, show (9:ℝ)=3^2 by norm_num, ← pow_mul]
    exact (pow_le_pow_left₀ (by positivity) (show Real.exp 1 ≤ 3 by linarith [Real.exp_one_lt_d9]) _).trans
      (pow_le_pow_right₀ (by norm_num) (by omega))
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow, Real.sq_sqrt (by positivity), pow_right_comm, Real.sq_sqrt (by positivity),
    pow_add, pow_right_comm (9:ℝ)]
  apply (mul_le_mul hp (pow_le_pow_left₀ (by positivity) hL 3) (by positivity) (by positivity)).trans
  rw [pow_right_comm (2:ℝ), mul_right_comm, ← mul_pow]
  gcongr
  norm_num

theorem lower (k : ℕ) :
    ∃ d : ℕ, d ∣ k+1 ∧ Real.sqrt k.factorial ≤ 12^k * |C Minimax.A002956Result.rows k d| := by
  obtain ⟨d, hd, h⟩ := GevreyLower.diagonal_witness k 0 rfl
  refine ⟨d,hd,?_⟩
  have hb : (k.factorial : ℝ) ≤ ((k+1:ℕ):ℝ)^k := by
    exact_mod_cast (Nat.factorial_le_pow k).trans (Nat.pow_le_pow_left (Nat.le_succ k) k)
  apply (Real.sqrt_le_sqrt hb).trans
  rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast_mul (by positivity), mul_comm, Real.rpow_mul_natCast (by positivity)]
  apply (GevreyLower.coarse k).trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  simpa [C,Power.weight,amplitude] using h

private theorem degree {g d k : ℕ} (hg : 0 < g) (hl : g+2*d=k+1) (hk : 0 < k) :
    (g:ℝ)^((g:ℝ)/2) * g * ((k+1:ℕ):ℝ)^d ≤ 9^k * Real.sqrt k.factorial := by
  apply le_trans _ (envelope hk)
  have h : (g:ℝ) ≤ ((k+1:ℕ):ℝ) := by exact_mod_cast (show g ≤ k+1 by omega)
  have he : (g:ℝ)^((g:ℝ)/2) = (Real.sqrt g)^g := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul_natCast (by positivity)]
    congr 1
    ring
  rw [he]
  apply le_trans (b := (Real.sqrt ((k+1:ℕ):ℝ))^g * ((k+1:ℕ):ℝ) * ((k+1:ℕ):ℝ)^d)
  · gcongr
  rw [show k+3=g+2+2*d by omega, pow_add, pow_add, pow_mul, Real.sq_sqrt (by positivity)]

private theorem term_bound {a : ℕ → ℕ → ℝ} {g d k : ℕ} (hg : 0 < g)
    (hl : g+2*d=k+1) (hk : 0 < k)
    (hb : |a g d| ≤ |lead g| * (72000:ℝ)^(k+1) *
       ((16*((k+1:ℕ):ℝ))/Real.sqrt g)^d) :
    |amplitude a g d| ≤ (24 * 72000^2 * 16 * 9 : ℝ)^k * Real.sqrt k.factorial := by
  have hs : 0 < Real.sqrt g := by positivity
  rw [amplitude, abs_mul, abs_mul, abs_pow, abs_of_pos hs]
  apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hb (abs_nonneg (factor g)))
    (pow_nonneg hs.le d)).trans
  rw [← mul_assoc, ← mul_assoc, prefactor hg, mul_assoc _ (_ ^ d) (_ ^ d),
      ← mul_pow, div_mul_cancel₀ _ hs.ne', mul_pow]
  calc
    _ = 24 * 72000^(k+1) * 16^d * ((g:ℝ)^((g:ℝ)/2) * g * ((k+1:ℕ):ℝ)^d) := by ring
    _ ≤ 24^k * (72000^2)^k * 16^k * (9^k * Real.sqrt k.factorial) := by
      have hm : (24:ℝ) ≤ 24^k := le_self_pow₀ (by norm_num) (by omega)
      rw [← pow_mul]
      exact mul_le_mul (mul_le_mul (mul_le_mul hm (pow_le_pow_right₀ (by norm_num) (by omega)) (by positivity) (by positivity))
        (pow_le_pow_right₀ (by norm_num) (by omega)) (by positivity) (by positivity))
        (degree hg hl hk) (by positivity) (by positivity)
    _ = _ := by simp only [mul_pow, mul_assoc]

/-- A pointwise upper bound for every representative of the periodic coefficients. -/
theorem upper {a : ℕ → ℕ → ℝ} (ha : Local a) {k : ℕ} (hk : 0 < k) (n : ℕ) :
    |C a k n| ≤ (2 * (24 * 72000^2 * 16 * 9) : ℝ)^k * Real.sqrt k.factorial := by
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply le_trans (b := ∑ _g ∈ Icc 1 (k+1), (24 * 72000^2 * 16 * 9 : ℝ)^k * Real.sqrt k.factorial)
  · apply sum_le_sum
    intro g h
    obtain ⟨hg, hu⟩ := mem_Icc.mp h
    rw [abs_mul]
    apply (mul_le_of_le_one_right (abs_nonneg _) (w_le g n)).trans
    unfold weight
    split
    · have he : g + 2*((k+1-g)/2)=k+1 := by omega
      exact term_bound hg he hk (row_coeff ha hg he.le)
    · rw [abs_zero]
      positivity
  rw [sum_const, nsmul_eq_mul, Nat.card_Icc, Nat.add_sub_cancel, mul_pow (2:ℝ), mul_assoc ((2:ℝ)^k)]
  have hl : ((k+1:ℕ):ℝ) ≤ 2^k := by exact_mod_cast (Nat.lt_two_pow_self (n:=k))
  apply mul_le_mul_of_nonneg_right hl
  positivity

/-- Every order has a divisor witness. The same upper estimate holds on all integers. -/
theorem exact_order {k : ℕ} (hk : 0 < k) :
    (∃ d : ℕ, d ∣ k+1 ∧ Real.sqrt k.factorial ≤ 12^k * |C Minimax.A002956Result.rows k d|) ∧
    (∀ n : ℕ, |C Minimax.A002956Result.rows k n| ≤
      (2 * (24 * 72000^2 * 16 * 9) : ℝ)^k * Real.sqrt k.factorial) :=
  ⟨lower k, upper local_rows hk⟩

end A002956.Power.Gevrey
