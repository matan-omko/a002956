import StencilBound

namespace A002956.PositiveStencil
noncomputable section
open Finset

/-- The smallest argument of a cap product is always safely inside
the positive half-line. Here u is its maximum possible removed mass. -/
theorem room {m n g b u : ℕ} (hn : 2*m^2 ≤ n) (hg : 0 < g) (hd : g ∣ n)
    (hl : g ≤ m) (hb : g*b ≤ m) (hu : u ≤ g*b^2) :
    ((n/g:ℕ):ℝ) / 4 ≤ ((n/g:ℕ):ℝ) + b - u - (g:ℝ)/24 := by
  have he : 2*(g*b^2) ≤ n/g := by
    apply Nat.le_of_mul_le_mul_left _ hg
    rw [Nat.mul_div_cancel' hd,show g*(2*(g*b^2))=2*(g*b)^2 by ring]
    exact (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hb _)).trans hn
  have hf : 2*g ≤ n/g := by
    apply Nat.le_of_mul_le_mul_left _ hg
    rw [Nat.mul_div_cancel' hd,show g*(2*g)=2*g^2 by ring]
    exact (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hl _)).trans hn
  have he' : 2*(u:ℝ) ≤ ((n/g:ℕ):ℝ) := by exact_mod_cast (Nat.mul_le_mul_left 2 hu).trans he
  have hf' : 2*(g:ℝ) ≤ ((n/g:ℕ):ℝ) := by exact_mod_cast hf
  linarith [Nat.cast_nonneg (α:=ℝ) g,Nat.cast_nonneg (α:=ℝ) b]

theorem base_le (g j : ℕ) : 4 * base g j ≤ 12 * (g:ℝ) := by
  have h : Real.pi^2 ≤ 16 := by nlinarith [Real.pi_pos,Real.pi_lt_four]
  unfold base mass
  nlinarith [mul_le_mul_of_nonneg_right h (Nat.cast_nonneg (α:=ℝ) g),
    mul_nonneg (sq_nonneg Real.pi) (Nat.cast_nonneg (α:=ℝ) j),Nat.cast_nonneg (α:=ℝ) g]

theorem row_bound {n g j b r : ℕ} (hd : g ∣ n) (hj : 24*j < g) (p : ℕ)
    {x : ℝ} (hx : ((n/g:ℕ):ℝ)/4 ≤ x) (s : List ℕ) (hs : ∀ h ∈ s, h ≤ b)
    (hr : 48*(g*b*r)^2 ≤ n) :
    (r:ℝ)^s.length * mixed s (bessel g j p) x ≤ 2^s.length * bessel g j p x := by
  refine bessel_bound hj p s r (le_trans (by positivity) hx) ?_
  intro h hh
  have hg : 0 < g := by omega
  have hq : 48*g*(r*h)^2 ≤ n/g := by
    apply Nat.le_of_mul_le_mul_left _ hg
    rw [Nat.mul_div_cancel' hd,show g*(48*g*(r*h)^2)=48*(g*h*r)^2 by ring]
    apply le_trans _ hr
    gcongr
    exact hs h hh
  have hi : 48*(g:ℝ)*(r*h : ℝ)^2 ≤ ((n/g:ℕ):ℝ) := by exact_mod_cast hq
  apply le_trans _ hx
  apply (mul_le_mul_of_nonneg_right (base_le g j) (sq_nonneg _)).trans
  linarith

end
end A002956.PositiveStencil
