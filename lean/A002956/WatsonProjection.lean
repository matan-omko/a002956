import A002956.WatsonOperator

namespace A002956.Watson
open Polynomial
noncomputable section

def V : ℝ[X] := 1-X
def H (k : ℕ) (p : ℝ[X]) := D V p - C (k:ℝ)*p
def R (g k : ℕ) := V^k * Q g k

theorem V_ne : V ≠ 0 := by
  intro h
  have he := congrArg (Polynomial.eval 0) h
  simp [V] at he

theorem D_V (k : ℕ) (p : ℝ[X]) :
    D V (V^k*p) = V^k * H k p := by
  rw [D_mul,D_power,H,show derivative V = -1 by simp [V]]
  ring

theorem H_one (k : ℕ) (p : ℝ[X]) :
    (H k p).eval 1 = -(k:ℝ)*p.eval 1 := by
  simp [H,D,V]

theorem V_op (g : ℕ) (p : ℝ[X]) :
    V * op g p = (1+X)*D V (D V p) + D V p + C (((g:ℝ)+2)^2)*V*p := by
  unfold op D V
  rw [derivative_mul,map_sub,derivative_one,derivative_X]
  ring

theorem R_next (g k : ℕ) : R g (k+1) = R g k - C (localCoeff g k)*B k := by
  apply Polynomial.funext
  intro u
  simp only [R,V,B,Zp,eval_mul,eval_pow,eval_sub,eval_X,eval_C,eval_one]
  rw [pow_succ (1-u),mul_assoc,← quotient_step,
    show 1-u^2=(1-u)*(1+u) by ring,mul_pow]
  ring

/-- Read the leading term of the ODE at u=1. Multiplying the equation
by (1-u) lets the Euler operator preserve the power (1-u)^(h+1). -/
theorem projection (g h : ℕ) (r : ℝ)
    (e : op g (R g (h+1)) = C r * B h) :
    localCoeff g (h+1) * ((2*(h:ℝ)+1)*(2*h+2)) = r := by
  let k := h+1
  let q := Q g k
  have he := congrArg (fun p => V*p) e
  change V * op g (V^k*q) = V*(C r*B h) at he
  rw [V_op,D_V,D_V] at he
  have hr : V*(C r*B h) = V^k*(C r*X*(1+X)^h) := by
    rw [B,show Zp=V*(1+X) by unfold Zp V; ring,mul_pow]
    unfold k
    rw [pow_succ]
    ring
  rw [hr] at he
  have hf : (1+X)*H k (H k q) + H k q + C (((g:ℝ)+2)^2)*V*q =
      C r*X*(1+X)^h := by
    apply mul_left_cancel₀ (pow_ne_zero k V_ne)
    rw [← he]
    ring
  have ha := congrArg (Polynomial.eval 1) hf
  simp only [eval_add,eval_mul,eval_C,eval_pow,eval_X,eval_one,H_one,
    show V.eval 1=0 by simp [V],mul_zero,zero_mul,add_zero,mul_one,
    show (1:ℝ)+1=2 by norm_num] at ha
  change q.eval 1 / 2^(h+1)*((2*(h:ℝ)+1)*(2*h+2)) = r
  unfold k at ha
  push_cast at ha
  rw [div_mul_eq_mul_div,div_eq_iff (by positivity),pow_succ]
  linear_combination 2 * ha

end
end A002956.Watson
