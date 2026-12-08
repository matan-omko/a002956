import Mathlib

/-! # Changing the spacing of Newton differences

For the unit shift Y, replace Y−1 by z=(Y^h−1)/h. If
F(Y)=∑ c_i (Y−1)^i, define F₀=F and F_{j+1}=Y F'_j − j h F_j.
The jet at (j,i) is F_j^(i)(1). In the new coordinate,
F_j(Y)=Y^(jh) (d/dz)^j F(Y). Thus column zero gives the new
Taylor coefficients after division by j!. -/

namespace A002956.EvenStep

def jet (h : ℕ) (c : ℕ → ℚ) : ℕ → ℕ → ℚ
  | 0, i => (i.factorial : ℚ) * c i
  | j+1, i => jet h c j (i+1) + ((i : ℚ) - j*h) * jet h c j i

def scaled (h : ℕ) (c : ℕ → ℚ) (j : ℕ) : ℚ := jet h c j 0

def coeff (h : ℕ) (c : ℕ → ℚ) (j : ℕ) : ℚ := scaled h c j / j.factorial

@[simp] theorem coeff_zero (h : ℕ) (c : ℕ → ℚ) : coeff h c 0 = c 0 := by
  simp [coeff, scaled, jet]

@[simp] theorem coeff_one (h : ℕ) (c : ℕ → ℚ) : coeff h c 1 = c 1 := by
  simp [coeff, scaled, jet]


private theorem init_even (c : ℕ → ℚ) (h₂ : ∃ z : ℤ, c 2 = z)
    (hd : ∀ i : ℕ, ∃ z : ℤ, (i : ℚ) * c i = z) (i : ℕ) (hi : 2 ≤ i) :
    ∃ z : ℤ, (i.factorial : ℚ) * c i = 2 * z := by
  rcases hi.eq_or_lt with rfl | hi'
  · obtain ⟨z,hz⟩ := h₂
    exact ⟨z, by rw [hz]; norm_num [Nat.factorial]⟩
  obtain ⟨z,hz⟩ := hd i
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show i ≠ 0 by omega)
  obtain ⟨m,hm⟩ : 2 ∣ k.factorial := Nat.dvd_factorial (by decide) (by omega)
  refine ⟨(m : ℤ)*z, ?_⟩
  rw [Nat.factorial_succ, hm, Int.cast_mul, ← hz]
  push_cast
  ring

private theorem high_even (h : ℕ) (c : ℕ → ℚ)
    (hi : ∀ i : ℕ, 2 ≤ i → ∃ z : ℤ, (i.factorial : ℚ) * c i = 2 * z) (j i : ℕ)
    (h₂ : 2 ≤ i) : ∃ z : ℤ, jet h c j i = 2 * z := by
  induction j generalizing i with
  | zero => exact hi i h₂
  | succ j ih =>
    obtain ⟨u,hu⟩ := ih (i+1) (by omega)
    obtain ⟨v,hv⟩ := ih i h₂
    refine ⟨u + ((i : ℤ) - j*h) * v, ?_⟩
    rw [jet, hu, hv]
    push_cast
    ring

private theorem first_odd (h : ℕ) (he : Even h) (c : ℕ → ℚ) (h₁ : c 1 = 1)
    (hi : ∀ i : ℕ, 2 ≤ i → ∃ z : ℤ, (i.factorial : ℚ) * c i = 2 * z)
    (j : ℕ) : ∃ z : ℤ, jet h c j 1 = 2 * (z : ℚ) + 1 := by
  obtain ⟨k,rfl⟩ := he
  induction j with
  | zero => exact ⟨0, by simp [jet,h₁]⟩
  | succ j ih =>
    obtain ⟨u,hu⟩ := high_even (k+k) c hi j 2 le_rfl
    obtain ⟨v,hv⟩ := ih
    refine ⟨u + v - (j : ℤ)*k*(2*v+1), ?_⟩
    rw [jet, hu, hv]
    push_cast
    ring

/-- The normalized derivative j! times the transformed coefficient is odd
at every positive order and every even spacing. The initial constant
can be an arbitrary rational. -/
theorem scaled_odd (h : ℕ) (he : Even h) (c : ℕ → ℚ) (h₁ : c 1 = 1)
    (h₂ : ∃ z : ℤ, c 2 = z) (hd : ∀ i : ℕ, ∃ z : ℤ, (i : ℚ) * c i = z)
    {j : ℕ} (hj : 0 < j) : ∃ z : ℤ, scaled h c j = 2 * (z : ℚ) + 1 := by
  obtain ⟨k, rfl⟩ := he
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
  unfold scaled
  induction j with
  | zero => exact ⟨0, by simp [jet,h₁]⟩
  | succ j ih =>
    obtain ⟨u,hu⟩ := first_odd (k+k) ⟨k,rfl⟩ c h₁ (init_even c h₂ hd) (j+1)
    obtain ⟨v,hv⟩ := ih (by omega)
    refine ⟨u - ((j : ℤ)+1)*k*(2*v+1), ?_⟩
    rw [jet,hu,hv]
    push_cast
    ring

theorem coeff_ne_zero (h : ℕ) (he : Even h) (c : ℕ → ℚ) (h₁ : c 1 = 1)
    (h₂ : ∃ z : ℤ, c 2 = z) (hd : ∀ i : ℕ, ∃ z : ℤ, (i : ℚ) * c i = z)
    {j : ℕ} (hj : 0 < j) : coeff h c j ≠ 0 := by
  obtain ⟨z,hz⟩ := scaled_odd h he c h₁ h₂ hd hj
  refine div_ne_zero ?_ (by positivity)
  rw [hz]
  intro heq
  have : 2 * z + 1 = 0 := by exact_mod_cast heq
  omega
end A002956.EvenStep
