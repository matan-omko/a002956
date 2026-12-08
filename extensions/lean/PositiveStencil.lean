import Mathlib

/-! # Finite differences of a positive power series

A cap factor 1 - Y^(-h), evaluated at the smallest shifted argument,
is a forward difference of step h. The elementary product identity for
X f, X(x)=x, avoids any Bessel differentiability assumptions.
-/

namespace A002956.PositiveStencil
noncomputable section

def difference (h : ℕ) (f : ℝ → ℝ) (x : ℝ) := f (x+h)-f x

def mixed : List ℕ → (ℝ → ℝ) → ℝ → ℝ
  | [], f => f
  | h::s, f => mixed s (difference h f)

def positive (f : ℝ → ℝ) : Prop :=
  ∀ (s : List ℕ) (x : ℝ), 0 ≤ x → 0 ≤ mixed s f x

theorem mixed_add (s : List ℕ) (f g : ℝ → ℝ) (x : ℝ) :
    mixed s (fun t => f t + g t) x = mixed s f x + mixed s g x := by
  induction s generalizing f g with
  | nil => rfl
  | cons h s ih =>
    have e : difference h (fun t => f t + g t) =
        (fun t => difference h f t + difference h g t) := by
      funext t
      unfold difference
      ring
    simp only [mixed, e, ih]

theorem mixed_mul (s : List ℕ) (c : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    mixed s (fun t => c * f t) x = c * mixed s f x := by
  induction s generalizing f with
  | nil => rfl
  | cons h s ih =>
    have e : difference h (fun t => c * f t) = (fun t => c * difference h f t) := by
      funext t
      exact (mul_sub _ _ _).symm
    simp only [mixed, e, ih]

theorem mixed_shift (s : List ℕ) (f : ℝ → ℝ) (x a : ℝ) :
    mixed s (fun t => f (t+a)) x = mixed s f (x+a) := by
  induction s generalizing f with
  | nil => rfl
  | cons h s ih =>
    have e : difference h (fun t => f (t+a)) = (fun t => difference h f (t+a)) := by
      funext t
      unfold difference
      rw [add_right_comm t]
    simp only [mixed, e, ih]

theorem positive_const (c : ℝ) (hc : 0 ≤ c) : positive (fun _ => c) := by
  intro s x hx
  induction s generalizing c with
  | nil => exact hc
  | cons h s ih =>
    have e : difference h (fun _ => c) = (fun _ => 0) := by funext; simp [difference]
    rw [mixed, e]
    exact ih 0 le_rfl

theorem positive_mul_X {f : ℝ → ℝ} (hf : positive f) :
    positive (fun t => t * f t) := by
  intro s x hx
  induction s generalizing f with
  | nil => exact mul_nonneg hx (hf [] x hx)
  | cons h s ih =>
    have e : difference h (fun t => t * f t) =
        (fun t => t * difference h f t + (h:ℝ) * f (t+h)) := by
      funext t
      unfold difference
      ring
    change 0 ≤ mixed s (difference h (fun t => t * f t)) x
    rw [e, mixed_add, mixed_mul s (h:ℝ) (fun t => f (t+h)), mixed_shift]
    exact add_nonneg (ih (f := difference h f) (fun u => hf (h::u)))
      (mul_nonneg (Nat.cast_nonneg _) (hf s _ (by positivity)))

theorem positive_pow (k : ℕ) : positive (fun t => t^k) := by
  induction k with
  | zero => simpa only [pow_zero] using positive_const 1 zero_le_one
  | succ k ih => simpa only [pow_succ'] using positive_mul_X ih

theorem mixed_hasSum {f : ℕ → ℝ → ℝ} {F : ℝ → ℝ}
    (h : ∀ x, 0 ≤ x → HasSum (fun k => f k x) (F x))
    (s : List ℕ) (x : ℝ) (hx : 0 ≤ x) :
    HasSum (fun k => mixed s (f k) x) (mixed s F x) := by
  induction s generalizing f F with
  | nil => exact h x hx
  | cons a s ih =>
    apply ih (f := fun k => difference a (f k)) (F := difference a F)
    intro t ht
    exact (h (t+a) (by positivity)).sub (h t ht)

theorem positive_series (c : ℕ → ℝ) (hc : ∀ k, 0 ≤ c k)
    (hs : ∀ x : ℝ, 0 ≤ x → Summable (fun k => c k * x^k)) :
    positive (fun t => ∑' k, c k * t^k) := by
  intro s x hx
  have h := mixed_hasSum (f := fun k t => c k * t^k)
    (F := fun t => ∑' k, c k * t^k) (fun t ht => (hs t ht).hasSum) s x hx
  rw [← h.tsum_eq]
  apply tsum_nonneg
  intro k
  rw [mixed_mul s (c k) (fun t => t^k)]
  exact mul_nonneg (hc k) (positive_pow k s x hx)

end
end A002956.PositiveStencil
