import EvenStep
import A002956.ShearDenominator
import A002956.CoeffNextSmall

/-! # Every transformed coefficient of the actual counting expansion is nonzero -/
namespace A002956.EvenStep
open Finset DeepProfile Transfer

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem two_two : Deep.coeff 2 2 = 3 := by
  rw [Deep.coeff_short (by decide : 0 < 2) (by decide : 0 < 2)]
  change (∑ b ∈ range 3, DeepNewton.coeff (stencil 2 b) 2) / (2:ℚ) = _
  simp only [sum_range_succ, sum_range_zero, zero_add, stencil]
  rw [show rowPoly 2 0 = [2] by decide +kernel,
      show rowPoly 2 1 = [4,-6,2] by decide +kernel,
      show rowPoly 2 2 = [10,-10,-22,22,16,-16,-4,4,0] by decide +kernel]
  decide +kernel

theorem quadratic_integral {g : ℕ} (hg : 0 < g) : ∃ z : ℤ, Deep.coeff g 2 = z := by
  rcases (show g = 1 ∨ g = 2 ∨ 3 ≤ g by omega) with rfl | rfl | h
  · simpa using Deep.denominator 1 2
  · exact ⟨3, by rw [two_two]; norm_num⟩
  · exact ⟨(g : ℤ)-1, by rw [Deep.quadratic_coeff h]; push_cast; rfl⟩

/-- At every positive order the transformed counting coefficient, multiplied
by the factorial of its order, is an odd integer. -/
theorem actual_odd {h g j : ℕ} (he : Even h) (hg : 0 < g) (hj : 0 < j) :
    ∃ z : ℤ, scaled h (Deep.coeff g) j = 2 * (z : ℚ) + 1 :=
  scaled_odd h he _ (Deep.linear_coeff hg) (quadratic_integral hg)
    (Deep.degree_integral hg) hj

theorem actual_ne_zero {h g j : ℕ} (he : Even h) (hg : 0 < g) (hj : 0 < j) :
    coeff h (Deep.coeff g) j ≠ 0 :=
  coeff_ne_zero h he _ (Deep.linear_coeff hg) (quadratic_integral hg)
    (Deep.degree_integral hg) hj

/-- The order-zero entry is unchanged and positive, since the empty multiset
is zero-sum-free. -/
theorem actual_ne_zero_all {h g : ℕ} (he : Even h) (hg : 0 < g) (j : ℕ) :
    coeff h (Deep.coeff g) j ≠ 0 := by
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · have hv : ZeroFree (0 : Counts g) := fun w hw _ =>
      le_antisymm hw (fun _ => Nat.zero_le _)
    haveI : Nonempty {v : Counts g // ZeroFree v} := ⟨⟨0,hv⟩⟩
    haveI : Finite {v : Counts g // ZeroFree v} := ProfileRow.kernel_finite hg
    have hc : 0 < Nat.card {v : Counts g // ZeroFree v} := Nat.card_pos
    rw [coeff_zero, Deep.constant_coeff hg]
    positivity
  · exact actual_ne_zero he hg hj

/-- Even spacing is also necessary for the stronger oddness assertion.
Order two alone detects the parity of the spacing. -/
theorem odd_iff_even {g : ℕ} (hg : 0 < g) (h : ℕ) :
    (∀ j : ℕ, 0 < j → ∃ z : ℤ, scaled h (Deep.coeff g) j = 2 * (z : ℚ) + 1) ↔
      Even h := by
  refine ⟨fun hodd => ?_, fun hh _ hj => actual_odd hh hg hj⟩
  obtain ⟨z, hz⟩ := hodd 2 (by decide)
  obtain ⟨w, hw⟩ := quadratic_integral hg
  have he : (h : ℚ) = 2 * ((w : ℚ) - (z : ℚ)) := by
    norm_num [scaled, jet, Nat.factorial, Deep.linear_coeff hg, hw] at hz
    linarith
  have he' : (h : ℤ) = 2 * (w - z) := by exact_mod_cast he
  rw [Nat.even_iff]
  omega

end A002956.EvenStep
