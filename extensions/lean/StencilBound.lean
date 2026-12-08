import PositiveBound

/-! # Amplifying a mixed difference

At any integer scale r the positive finite differences of the kernel
are at most its value times (2/r) per step, provided every amplified
step fits within the one-step doubling radius.
-/
namespace A002956.PositiveStencil
noncomputable section

theorem mixed_step (s : List ℕ) (h : ℕ) (f : ℝ → ℝ) (x : ℝ) :
    mixed (h::s) f x = mixed s f (x+h) - mixed s f x := by
  have e : difference h f = fun t => f (t+h) + (-1:ℝ) * f t := by
    funext t
    simp [difference, sub_eq_add_neg]
  rw [mixed, e, mixed_add, mixed_shift, mixed_mul]
  ring

theorem amplify {f : ℝ → ℝ} (hf : positive f) (s : List ℕ) (h r : ℕ)
    {x : ℝ} (hx : 0 ≤ x) :
    (r:ℝ)*mixed (h::s) f x ≤ mixed s f (x+r*h) := by
  have mono (k : ℕ) : mixed (h::s) f x ≤ mixed (h::s) f (x+k*h) := by
    induction k with
    | zero => simp
    | succ k ih =>
      have he := hf (h::h::s) (x+k*h) (by positivity)
      rw [mixed_step] at he
      rw [Nat.cast_succ, add_mul, one_mul, ← add_assoc]
      exact ih.trans (sub_nonneg.mp he)
  induction r with
  | zero => simpa using hf s x hx
  | succ r ih =>
    have he := mono r
    rw [mixed_step s h f (x+r*h)] at he
    rw [Nat.cast_succ, add_mul, add_mul, one_mul, one_mul, ← add_assoc]
    linarith

theorem mixed_double {f : ℝ → ℝ} (hf : positive f) (s : List ℕ) (r : ℕ)
    {x : ℝ} (hx : 0 ≤ x)
    (hd : ∀ h ∈ s, ∀ t : ℝ, x ≤ t → f (t+r*h) ≤ 2 * f t) :
    (r:ℝ)^s.length * mixed s f x ≤ 2^s.length * f x := by
  induction s generalizing x with
  | nil => simp [mixed]
  | cons h s ih =>
    have hl : x ≤ x+(r:ℝ)*h := by exact le_add_of_nonneg_right (by positivity)
    have ht := ih (hx.trans hl) (fun i hi t he => hd i (List.mem_cons_of_mem h hi) t (hl.trans he))
    rw [List.length_cons, pow_succ, mul_assoc]
    apply (mul_le_mul_of_nonneg_left (amplify hf s h r hx) (by positivity : 0 ≤ (r:ℝ)^s.length)).trans
    apply ht.trans
    rw [pow_succ, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hd h List.mem_cons_self x le_rfl) (by positivity)

theorem bessel_bound {g j : ℕ} (hj : 24*j < g) (p : ℕ)
    (s : List ℕ) (r : ℕ) {x : ℝ} (hx : 0 ≤ x)
    (hd : ∀ h ∈ s, 4*base g j*((r:ℝ)*h)^2 ≤ x) :
    (r:ℝ)^s.length * mixed s (bessel g j p) x ≤ 2^s.length * bessel g j p x := by
  have hg := mass_pos hj
  have hbase : 0 ≤ base g j := by unfold base; positivity
  have hv : 0 ≤ order g := by unfold order; positivity
  have hs : 0 ≤ scale g j p := by
    by_cases hp : 0 < p
    · exact (scale_pos hj hp).le
    simp [scale, show p=0 by omega]
  refine mixed_double (bessel_positive hj p) s r hx ?_
  intro h hh t ht
  have hl : t ≤ t+(r:ℝ)*h := le_add_of_nonneg_right (by positivity)
  unfold bessel
  rw [mul_left_comm (2:ℝ)]
  exact mul_le_mul_of_nonneg_left (kernel_double hv hbase (hx.trans ht) hl
    (by rw [add_sub_cancel_left]; exact (hd h hh).trans (ht.trans hl))) hs

end
end A002956.PositiveStencil
