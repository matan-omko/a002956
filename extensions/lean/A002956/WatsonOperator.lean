import A002956.WatsonTaylor
import A002956.AllColorsODE

namespace A002956.Watson
open Polynomial
noncomputable section

def op (g : ℕ) (p : ℝ[X]) : ℝ[X] :=
  (1-X^2)*derivative (derivative p) - X*derivative p + C (((g:ℝ)+2)^2)*p

def D (a p : ℝ[X]) : ℝ[X] := a*derivative p

theorem D_power (a : ℝ[X]) (k : ℕ) :
    D a (a^k) = C (k:ℝ) * derivative a * a^k := by
  cases k with
  | zero => simp [D]
  | succ k => rw [D,derivative_pow_succ,Nat.cast_add,Nat.cast_one,pow_succ]; ring

theorem D_mul (a p q : ℝ[X]) : D a (p*q) = D a p*q + p*D a q := by
  simp only [D,derivative_mul]; ring

theorem D_C_mul (a p : ℝ[X]) (r : ℝ) : D a (C r*p) = C r * D a p := by
  simp only [D,derivative_C_mul]; ring

theorem D_sub (a p q : ℝ[X]) : D a (p-q) = D a p-D a q := by
  simp only [D,map_sub,mul_sub]

theorem op_sub (g : ℕ) (p q : ℝ[X]) :
    op g (p-q) = op g p - op g q := by
  simp only [op,map_sub]; ring

theorem op_C_mul (g : ℕ) (r : ℝ) (p : ℝ[X]) :
    op g (C r*p) = C r*op g p := by
  simp only [op,derivative_C_mul]; ring

def Zp : ℝ[X] := 1-X^2

def B (k : ℕ) : ℝ[X] := X*Zp^k

theorem Zp_ne : Zp ≠ 0 := by
  intro h
  have hh := congrArg (Polynomial.eval 0) h
  simp [Zp] at hh

theorem D_Zp (k : ℕ) : D Zp (Zp^k) = -(C (2*(k:ℝ))) * X * Zp^k := by
  rw [D_power,Zp,map_sub,derivative_one,derivative_sq,derivative_X,map_mul]; ring

theorem D_B (k : ℕ) : D Zp (B k) =
    C (2*(k:ℝ)+1) * Zp^(k+1) - C (2*(k:ℝ)) * Zp^k := by
  rw [B,D_mul,D_Zp,pow_succ]
  unfold D Zp
  rw [derivative_X,map_add,map_mul,map_one]
  ring

theorem D_op (g : ℕ) (p : ℝ[X]) :
    Zp * op g p = D Zp (D Zp p) + X * D Zp p + C (((g:ℝ)+2)^2)*Zp*p := by
  unfold op D Zp
  rw [derivative_mul,map_sub,derivative_one,derivative_sq,derivative_X]
  rw [map_ofNat]
  ring

theorem op_B_zero (g : ℕ) : op g (B 0) = C (((g:ℝ)+2)^2-1) * B 0 := by
  simp [op,B]
  ring

theorem op_B_succ (g h : ℕ) :
    op g (B (h+1)) =
      C ((2*(h:ℝ)+1)*(2*h+2))*B h +
      C (((g:ℝ)+2)^2-(2*((h:ℝ)+1)+1)^2)*B (h+1) := by
  apply mul_left_cancel₀ Zp_ne
  rw [D_op,D_B,D_sub,D_C_mul,D_C_mul,D_Zp,D_Zp]
  simp only [B,pow_succ,Nat.cast_add,Nat.cast_one,map_mul,map_add,map_sub,map_pow,
    map_one,map_ofNat]
  ring

end
end A002956.Watson
