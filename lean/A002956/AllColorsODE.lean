import A002956.WatsonDefs

namespace A002956.AllColors
open Polynomial
noncomputable section

/-- A first-order identity obtained from the two-step Chebyshev recurrence. -/
theorem chebyshev_first (n : ℕ) :
    (1-X^2)*derivative (Watson.T n) =
      (n : Polynomial ℝ)*(X*Watson.T n - Watson.T (n+1)) := by
  induction n using Nat.twoStepInduction with
  | zero => simp [Watson.T]
  | one => norm_num [Watson.T]; ring
  | more n h h' =>
    have e : Watson.T (n+2) = 2*X*Watson.T (n+1)-Watson.T n := rfl
    have f : Watson.T (n+2+1) = 2*X*Watson.T (n+2)-Watson.T (n+1) := rfl
    rw [show n+1+1=n+2 by omega,e] at h'
    rw [f,e]
    simp only [derivative_sub,derivative_mul,derivative_ofNat,derivative_X]
    push_cast at h' ⊢
    linear_combination 2 * X * h' - h

/-- Chebyshev differential equation, as an identity of real polynomials. -/
theorem chebyshev_ode (n : ℕ) :
    (1-X^2)*derivative (derivative (Watson.T n)) - X*derivative (Watson.T n) +
      C ((n:ℝ)^2)*Watson.T n = 0 := by
  have he (m : ℕ) : C ((m:ℝ)^2) = (m:Polynomial ℝ)^2 := by simp
  rw [he]
  induction n using Nat.twoStepInduction with
  | zero => simp [Watson.T]
  | one => simp [Watson.T]
  | more n h h' =>
    have e : Watson.T (n+2) = 2*X*Watson.T (n+1)-Watson.T n := rfl
    have u := chebyshev_first (n+1)
    rw [show n+1+1=n+2 by omega,e] at u
    rw [e]
    simp only [derivative_sub,derivative_mul,derivative_ofNat,derivative_X,
      derivative_add, derivative_zero, derivative_one]
    push_cast at h' u ⊢
    linear_combination 2 * X * h' - h + 4 * u

end
end A002956.AllColors
