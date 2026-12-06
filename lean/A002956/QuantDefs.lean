import A002956.ExplicitThreshold

namespace A002956.Explicit
open Real Descent
noncomputable section

def Envelope (n g q : ℕ) : Prop :=
  ∀ m : ℕ, q ≤ m → (m:ℝ) ≤ q+10^17*√q →
    partitionPart g m ≤ exp (10^25) * Z n / (q:ℝ)^(((g:ℝ)+3)/4)

theorem q_big {n g q : ℕ} (h : Range n) (eq : n=g*q) (hi : g≤41600000) : 10^50 ≤ q := by
  have hn := h.huge.large.pos
  have hx : (2:ℝ)^200 ≤ n := by
    refine (pow_le_pow_left₀ (by norm_num) (show 2 ≤ exp 1 by linarith [add_one_le_exp 1]) 200).trans ?_
    rw [← exp_nat_mul, ← le_log_iff_exp_le hn]
    unfold Range at h
    push_cast
    linarith
  have hy : 2^200 ≤ n := by exact_mod_cast hx
  by_contra! hq
  have := Nat.mul_le_mul hi hq.le
  omega
end
end A002956.Explicit
