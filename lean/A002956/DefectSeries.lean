import A002956.CoeffNext
import Mathlib.RingTheory.PowerSeries.Binomial
import Mathlib.RingTheory.PowerSeries.PiTopology

/-! # One integral generating series per number of colours

A defect polynomial is evaluated at the unit 1+X using the binomial expansion
for every integer shift. The sum over defects converges coefficientwise,
independently of their order. -/

namespace A002956.Deep
open Filter Finset DeepProfile LiftedParts
open scoped PowerSeries.WithPiTopology
noncomputable section

private theorem choose_newton (s : ℤ) (j : ℕ) :
    ((Ring.choose s j : ℤ) : ℚ) = newtonCoeff s j := by
  induction j generalizing s with
  | zero => simp [newtonCoeff]
  | succ j ih =>
    have h (i : ℤ) : ((Ring.choose (i+1) (j+1) : ℤ) : ℚ) = newtonCoeff (i+1) (j+1) ↔
        ((Ring.choose i (j+1) : ℤ) : ℚ) = newtonCoeff i (j+1) := by
      rw [Ring.choose_succ_succ, Int.cast_add, ih, DeepNewton.pascal, add_comm, add_left_inj]
    refine Int.induction_on s ?_ (fun i hi => (h i).mpr hi) ?_
    · simp [Ring.choose_zero_succ,DeepNewton.zero_coeff]
    · intro i hi
      apply (h _).mp
      simpa using hi

/-- Substitute 1+X in an integer Laurent polynomial of shifts. -/
def atShift (t : List (ℤ × ℤ)) : PowerSeries ℤ :=
  (t.map fun (s,c) => PowerSeries.C ℤ c * PowerSeries.binomialSeries ℤ s).sum

theorem atShift_coeff (t : List (ℤ × ℤ)) (j : ℕ) :
    (PowerSeries.coeff ℤ j (atShift t) : ℚ) = DeepNewton.coeff t j := by
  induction t with
  | nil => simp [atShift,DeepNewton.coeff]
  | cons p t ih =>
    obtain ⟨s,c⟩ := p
    change (PowerSeries.coeff ℤ j (PowerSeries.C ℤ c * PowerSeries.binomialSeries ℤ s +
      atShift t) : ℚ) = _
    rw [map_add,Int.cast_add,ih,PowerSeries.coeff_C_mul,PowerSeries.binomialSeries_coeff,
      zsmul_eq_mul,mul_one,Int.cast_mul,Int.cast_id,choose_newton,DeepNewton.coeff_cons]

/-- T_{g,b}(1+X) in ℤ[[X]]. -/
def defectTerm (g b : ℕ) : PowerSeries ℤ := atShift (stencil g b)

theorem defect_dvd {g b : ℕ} (hg : 0<g) (hb : 0<b) :
    (PowerSeries.X : PowerSeries ℤ) ^ colourDepth g b ∣ defectTerm g b := by
  apply PowerSeries.X_pow_dvd_iff.mpr
  intro i hi
  have h := (atShift_coeff (stencil g b) i).trans (colour_vanish hg hb hi)
  unfold defectTerm
  exact_mod_cast h

private def width (g j : ℕ) := 2*(j-1)/g + 2

private theorem stable_sum {g d : ℕ} (hg : 0<g) {s : Finset ℕ} (hs : range (width g d) ⊆ s)
    {j : ℕ} (hj : j ≤ d) :
    PowerSeries.coeff ℤ j (∑ b ∈ s, defectTerm g b) =
      ∑ b ∈ range (width g j), PowerSeries.coeff ℤ j (defectTerm g b) := by
  rw [map_sum]
  symm
  apply sum_subset
  · exact Subset.trans (range_mono (Nat.add_le_add_right
      (Nat.div_le_div_right (Nat.mul_le_mul_left 2 (Nat.sub_le_sub_right hj 1))) 2)) hs
  intro b _ hb
  rw [mem_range,width] at hb
  have hu : 2*(j-1) < (b-1)*g := (Nat.div_lt_iff_lt_mul hg).mp (by omega)
  rw [mul_comm (b-1)] at hu
  apply (PowerSeries.X_pow_dvd_iff.mp (defect_dvd hg (show 0<b from lt_of_lt_of_le (Nat.succ_pos _) (le_of_not_gt hb)))) j
  unfold colourDepth
  omega

/-- The coefficientwise sum over all defects. -/
def defectSeries (g : ℕ) : PowerSeries ℤ :=
  ∑' b : ℕ, defectTerm g b

theorem defect_hasSum {g : ℕ} (hg : 0<g) :
    HasSum (defectTerm g) (defectSeries g) := by
  apply Summable.hasSum
  refine ⟨PowerSeries.mk (fun j => ∑ b ∈ range (width g j),
    PowerSeries.coeff ℤ j (defectTerm g b)), ?_⟩
  apply (PowerSeries.WithPiTopology.tendsto_iff_coeff_tendsto ℤ _ _ _).mpr
  intro j
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_ge_atTop (range (width g j))] with s hs
  rw [PowerSeries.coeff_mk]
  exact (stable_sum hg hs (le_refl j)).symm

private theorem defectSeries_eq {g : ℕ} (hg : 0<g) (j : ℕ) :
    PowerSeries.coeff ℤ j (defectSeries g) =
      ∑ b ∈ range (width g j), PowerSeries.coeff ℤ j (defectTerm g b) := by
  have h := (PowerSeries.WithPiTopology.tendsto_iff_coeff_tendsto ℤ _ _ _).mp
    (defect_hasSum hg) j
  apply tendsto_nhds_unique h
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_ge_atTop (range (width g j))] with s hs
  exact (stable_sum hg hs (le_refl j)).symm

/-- Every finite set containing the indicated initial defects gives all
coefficients through degree d simultaneously. -/
theorem defect_congr {g d : ℕ} (hg : 0<g) {s : Finset ℕ}
    (hs : range (2*(d-1)/g + 2) ⊆ s) :
    (PowerSeries.X : PowerSeries ℤ) ^ (d+1) ∣ defectSeries g - ∑ b ∈ s, defectTerm g b := by
  apply PowerSeries.X_pow_dvd_iff.mpr
  intro j hj
  rw [map_sub,defectSeries_eq hg,stable_sum hg (d:=d) hs (Nat.le_of_lt_succ hj),sub_self]

/-- The integral series recovers every rational forward-difference coefficient. -/
theorem defect_coeff {g : ℕ} (hg : 0<g) (j : ℕ) :
    (PowerSeries.coeff ℤ j (defectSeries g) : ℚ) = (g:ℚ) * coeff g j := by
  rw [defectSeries_eq hg,Int.cast_sum]
  simp only [defectTerm,atShift_coeff,width]
  rcases j with _|j
  · have he := colour_vanish (b:=1) (j:=0) hg (by decide) (by simp [colourDepth])
    rw [constant_coeff hg,mul_div_cancel₀ _ (by positivity : (g:ℚ) ≠ 0)]
    simp [sum_range_succ,he,(stencil_zero hg).1]
  · rw [coeff_short hg (Nat.succ_pos j),mul_div_cancel₀ _ (by positivity : (g:ℚ) ≠ 0)]

end
end A002956.Deep
