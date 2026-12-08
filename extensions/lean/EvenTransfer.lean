import EvenStep

/-! # Finite difference transfer

In the variable X = Y−1 the normalized h-step difference is W=(Y^h−1)/h.
The recursion in EvenStep computes the unique change of coordinates in
every truncated polynomial ring. No analytic convergence is required. -/

namespace A002956.EvenStep
open Polynomial Finset
noncomputable section

/-- Normalized difference polynomial in the unit difference. -/
def W (h : ℕ) : ℚ[X] := C (h : ℚ)⁻¹ * ((X+1)^h-1)

/-- The polynomial truncation through degree d. -/
def trunc (c : ℕ → ℚ) (d : ℕ) : ℚ[X] := ∑ i ∈ range (d+1), C (c i) * X^i

variable {h d : ℕ}

private theorem trunc_at (c : ℕ → ℚ) {i : ℕ} (hi : i ≤ d) :
    (trunc c d).coeff i = c i := by
  simp [trunc, finset_sum_coeff, coeff_C_mul_X_pow, show i < d+1 by omega]

private theorem euler_pow (n : ℕ) :
    (X+1 : ℚ[X]) * derivative ((X+1)^n) = C (n : ℚ) * (X+1)^n := by
  cases n with
  | zero => simp
  | succ n =>
    rw [derivative_pow_succ,pow_succ]
    simp only [map_add, derivative_X, derivative_one, add_zero, Nat.cast_succ]
    ring

private theorem euler_step (hh : 0 < h) :
    (X+1) * derivative (W h) = (X+1)^h := by
  have hn : (h:ℚ) ≠ 0 := by positivity
  rw [W,derivative_C_mul,map_sub,derivative_one,sub_zero,mul_left_comm,
    euler_pow,←mul_assoc,←map_mul,inv_mul_cancel₀ hn,map_one,one_mul]

private theorem euler_prod (hh : 0 < h) (j : ℕ) (q : ℚ[X]) :
    (X+1) * derivative ((X+1)^(j*h) * q.comp (W h)) -
        C ((j:ℚ)*h) * ((X+1)^(j*h) * q.comp (W h)) =
    (X+1)^((j+1)*h) * (derivative q).comp (W h) := by
  rw [derivative_mul,derivative_comp,mul_add,←mul_assoc,euler_pow,Nat.cast_mul,
    mul_left_comm (X+1) ((X+1)^(j*h)),←mul_assoc (X+1) (derivative (W h)),
    euler_step hh,add_mul,one_mul,pow_add]
  ring

private theorem euler_coeff (j h i : ℕ) (q : ℚ[X]) :
    (i.factorial:ℚ) * ((X+1) * derivative q - C ((j:ℚ)*h) * q).coeff i =
    ((i+1).factorial:ℚ) * q.coeff (i+1) +
      ((i:ℚ)-j*h) * (i.factorial * q.coeff i) := by
  cases i <;>
    simp only [add_mul,one_mul,coeff_sub,coeff_add,coeff_X_mul,coeff_X_mul_zero,
      coeff_C_mul,coeff_derivative,Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,
      Nat.cast_one,Nat.cast_zero] <;> ring

/-- The chain rule connects the recurrence to actual polynomial substitution. -/
theorem jet_comp (hh : 0 < h) (q : ℚ[X]) (j i : ℕ) :
    jet h (q.comp (W h)).coeff j i =
    (i.factorial:ℚ) * ((X+1)^(j*h) * ((derivative^[j]) q).comp (W h)).coeff i := by
  induction j generalizing i with
  | zero => simp [jet]
  | succ j ih =>
    rw [jet,ih,ih,←euler_coeff,Function.iterate_succ_apply',euler_prod hh]

theorem scaled_comp (hh : 0 < h) (q : ℚ[X]) (j : ℕ) :
    scaled h (q.comp (W h)).coeff j = (j.factorial:ℚ) * q.coeff j := by
  rw [scaled,jet_comp hh,coeff_zero_eq_eval_zero,eval_mul,eval_comp]
  have hz : eval 0 (W h) = 0 := by simp [W]
  rw [hz,←coeff_zero_eq_eval_zero ((derivative^[j]) q),coeff_iterate_derivative]
  simp [Nat.descFactorial_self,nsmul_eq_mul]

/-- Equality of scaled derivative data up to d determines the input up to d. -/
theorem scaled_injective {a b : ℕ → ℚ} (hs : ∀ j ≤ d, scaled h a j = scaled h b j) :
    ∀ i ≤ d, a i = b i := by
  have hji : ∀ i j, i + j ≤ d → jet h a j i = jet h b j i := by
    intro i
    induction i with
    | zero => intro j hj; exact hs j (by omega)
    | succ i ih =>
      intro j hj
      have he := ih (j+1) (by omega)
      rw [jet,jet,ih j (by omega)] at he
      exact add_right_cancel he
  intro i hi
  have he := hji i 0 (by omega)
  rw [jet,jet] at he
  exact mul_left_cancel₀ (by positivity : (i.factorial:ℚ) ≠ 0) he

/-- Truncating in the new step changes the operator only in degree d+1 and up. -/
theorem transfer (hh : 0 < h) (c : ℕ → ℚ) (d : ℕ) :
    X^(d+1) ∣ trunc c d - (trunc (coeff h c) d).comp (W h) := by
  have he : ∀ j ≤ d, scaled h c j =
      scaled h ((trunc (coeff h c) d).comp (W h)).coeff j := by
    intro j hj
    rw [scaled_comp hh,trunc_at _ hj,coeff,mul_div_cancel₀ _ (by positivity)]
  rw [X_pow_dvd_iff]
  intro i hi
  rw [coeff_sub,trunc_at _ (by omega),sub_eq_zero]
  exact scaled_injective he i (by omega)

end
end A002956.EvenStep
