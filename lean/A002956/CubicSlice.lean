import A002956.CubicProduct
import A002956.CubicCount
import A002956.NewtonSignHorner

/-! # Evaluating the one-colour row at a cube root of unity -/
namespace A002956.Cubic
open Finset Transfer
open scoped Classical
noncomputable section

variable {R : Type*} [CommRing R] {z : R}

/-- For nonzero total residue, the singleton and doubleton ledgers
give the two terms in each summand of the slice. -/
theorem slice_of_cube (hz : z^3=1) {m s : ℕ} (hs : s=1 ∨ s=2) :
    horner z (rowPoly 1 (3*m+2*s)) = slice z m (3-s) := by
  have hb : 3*m+2*s=3*m+2*s := rfl
  rw [horner_row_one]
  simp_rw [weighted_count z hz hs hb]
  rw [sum_add_distrib,band_sum z hz hs hb (by omega) (.inl rfl),pow_zero,mul_one,sum_comm]
  rw [slice,show 3-(3-s)=s by omega,show m+3-(3-s)=m+s by omega,mul_add]
  congr 1
  rw [mul_sum,mul_sum]
  apply sum_congr rfl
  intro j hj
  have hj' := mem_range.mp hj
  have hd : (3*j+s)%3=s ∧ 3*j+s≤3*(m-j)+s ∧ 2*(3*j+s)≤3*m+2*s := by omega
  rw [sum_add_distrib,band_sum z hz hs hb (by omega) (.inr hd),
    band_sum z hz hs hb (by omega) (.inl rfl),show m-j+1=m+1-j by omega,
    pow_add z (3*j),pow_mul,hz,one_pow]
  ring

private theorem cube (hz : z^2+z+1=0) : z^3=1 := by
  linear_combination (z-1)*hz

theorem slice_two (hz : z^2+z+1=0) (m : ℕ) :
    horner z (rowPoly 1 (3*m+2)) = slice z m 2 :=
  slice_of_cube (m:=m) (s:=1) (cube hz) (.inl rfl)

theorem slice_three (hz : z^2+z+1=0) (m : ℕ) :
    horner z (rowPoly 1 (3*m+3)) = 0 := by
  rw [horner_row_one]
  exact sum_eq_zero fun x _ => weighted_zero z (cube hz) (by omega) (by omega) x

theorem slice_four (hz : z^2+z+1=0) (m : ℕ) :
    horner z (rowPoly 1 (3*m+4)) = slice z m 1 :=
  slice_of_cube (m:=m) (s:=2) (cube hz) (.inr rfl)

end
end A002956.Cubic
