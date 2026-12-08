import EvenProfile

/-! # The smallest even spacings with a common minimum change of mass

Choose an integer m ≥ 1. In row g, round m/g up to the next even integer.
The total mass change at any node still lies within 9m²/16 when g+2i ≤ m.
-/
namespace A002956.EvenStep

def rounded (m g : ℕ) := 2 * (m ⌈/⌉ (2*g))

variable {m g i : ℕ}

theorem rounded_even (m g : ℕ) : Even (rounded m g) :=
  ⟨_, two_mul _⟩

theorem rounded_lower (m : ℕ) (hg : 0 < g) : m ≤ g * rounded m g := by
  have hp : 0 < 2*g := by omega
  have h : m ≤ 2*g * (m ⌈/⌉ (2*g)) := (ceilDiv_le_iff_le_mul hp).mp le_rfl
  rwa [rounded,←mul_assoc,mul_comm g 2]

theorem rounded_pos (hm : 0 < m) (hg : 0 < g) : 0 < rounded m g := by
  have hh := rounded_lower m hg
  by_contra! h
  rw [Nat.eq_zero_of_le_zero h,mul_zero] at hh
  omega

theorem rounded_upper (m : ℕ) (hg : 0 < g) : g * rounded m g < m + 2*g := by
  rw [rounded,←mul_assoc,mul_comm g 2,Nat.ceilDiv_eq_add_pred_div]
  have h := Nat.mul_div_le (m+2*g-1) (2*g)
  omega

theorem rounded_least (m : ℕ) (hg : 0 < g) :
    IsLeast {r : ℕ | Even r ∧ m ≤ g*r} (rounded m g) := by
  refine ⟨⟨rounded_even _ _,rounded_lower _ hg⟩,?_⟩
  rintro _ ⟨⟨k,rfl⟩,hk⟩
  have he : (m ⌈/⌉ (2*g)) ≤ k :=
    (ceilDiv_le_iff_le_mul (by omega : 0 < 2*g)).mpr (by convert hk using 1; ring)
  unfold rounded
  omega

/-- The sharp continuous envelope for the displacement measured before
passing to the quotient. -/
theorem node_shift (hg : 0 < g) (hi : g+2*i ≤ m) :
    16 * g * (i * rounded m g) ≤ 9 * m^2 := by
  have hu := (rounded_upper m hg).le
  have ht := Nat.mul_le_mul_right (2*i) hu
  have hs := Nat.mul_le_mul_left (m+2*g) hi
  have hs' : 0 ≤ ((m:ℤ)-4*g)^2 := sq_nonneg _
  zify at ht hs ⊢
  linarith

theorem node_mass (hg : 0 < g) (hi : g+2*i ≤ m) (q : ℕ) :
    16 * (g*(q+i*rounded m g)) ≤ 16 * (g*q) + 9 * m^2 := by
  rw [mul_add,mul_add]
  exact Nat.add_le_add_left (by simpa [mul_assoc] using node_shift hg hi) _

end A002956.EvenStep
