import A002956.CubicSlice
import A002956.DefectRootInf
import A002956.DefectSignSum
import A002956.DefectSignGap

/-! # Arithmetic nonvanishing in the one-colour row

Evaluate the difference series at a nilpotent difference of a primitive
cube root. A denominator of 19 obstructs integral polynomiality.
The height bound makes this obstruction quantitative. -/
namespace A002956.Cubic
open Finset
noncomputable section

private theorem twice (R : Type) [CommRing R] (z : R) (k : ℕ)
    (hz : z^2+z+1=0) (hk : 0<k) (hu : (z^2-1)^k=0) :
    38 * atU (z^2-1) k (Deep.defectSeries 1) = 56+8*(z^2-1) := by
  have hinv : (1+(z^2-1))*z=1 := by linear_combination (z-1)*hz
  rw [specialize (g:=1) (by decide) hu hinv hk (range_mono (by omega : 2*(k-1)+2 ≤ 3*k+2)),
    add_sub_cancel, sum_rows hz hu (slice_two hz) (slice_three hz) (slice_four hz)]

theorem cancel_two {R : Type*} [CommRing R] {z d : R} {k : ℕ} (hz : z^2+z+1=0)
    (hu : (z^2-1)^k=0) (hd : 2*d=0) : d=0 := by
  have h3 : (3:R)^k=0 := by
    rw [show (3:R)= -z*(z^2-1)^2 by linear_combination (z^3-z^2-2*z+3)*hz,
      mul_pow,←pow_mul,mul_comm 2 k,pow_mul,hu,zero_pow (by decide : (2:ℕ)≠0),mul_zero]
  have hs (i : ℕ) : (3:R)^i*d=d := by
    induction i with
    | zero => simp
    | succ i ih => rw [pow_succ',mul_assoc,ih]; linear_combination hd
  exact (hs k).symm.trans (by rw [h3,zero_mul])

/-- The identity 19 G₁(z²−1) = 28+4(z²−1), valid to arbitrary
nilpotent precision in the ramified third cyclotomic extension. -/
theorem cubic_value {R : Type} [CommRing R] (z : R) (k : ℕ)
    (hz : z^2+z+1=0) (hk : 0<k) (hu : (z^2-1)^k=0) :
    19 * atU (z^2-1) k (Deep.defectSeries 1) = 28+4*(z^2-1) := by
  let d := 19 * atU (z^2-1) k (Deep.defectSeries 1) - (28+4*(z^2-1))
  have hd : 2*d=0 := by unfold d; linear_combination twice R z k hz hk hu
  exact sub_eq_zero.mp (cancel_two hz hu hd)

/-- Every indicated interval contains a nonzero Newton coefficient. -/
theorem first_row_gap (N : ℕ) :
    ∃ j ∈ Ico N (2*precision N), Deep.coeff 1 j ≠ 0 := by
  apply row_gap (D:=19) (C:=28) (B:=4) (by decide) (by decide) (by decide) (by decide)
    (by intro b; omega) _ N
  intro R _ z k hz hk hu
  simpa using cubic_value z k hz hk hu

theorem first_row_infinite (N : ℕ) : ∃ j ≥ N, Deep.coeff 1 j ≠ 0 := by
  obtain ⟨j,hj,hn⟩ := first_row_gap N
  exact ⟨j,(mem_Ico.mp hj).1,hn⟩

end
end A002956.Cubic
