import A002956.LindemannNumeric
import Mathlib.FieldTheory.Galois.Basic
import Mathlib.FieldTheory.Normal.Closure
import Mathlib.Analysis.Complex.IsIntegral
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.RingTheory.Algebraic.Integral
import Mathlib.RingTheory.Localization.Integral

/-!
A specialization of Lindemann's argument to `exp z = -1`.
The product of the factors `1 + exp (σ z)` vanishes. In its expansion
keep the *subsets* as indices, so that repeated subset sums need no
multiplicity bookkeeping. The empty subset guarantees a positive
constant term and left translation gives the permutation action.
-/

namespace LindemannWeierstrass

open Finset Polynomial

variable {K : Type} [Field K] [Algebra ℚ K] [FiniteDimensional ℚ K]
  [Algebra K ℂ]

theorem conjugate_product (x : K) (hx : Complex.exp (algebraMap K ℂ x) = -1) :
    ∃ (s : Finset (Finset (K ≃ₐ[ℚ] K))) (w : ℤ) (b : ↥s → K),
      w ≠ 0 ∧ (w : ℂ) + ∑ i, Complex.exp (algebraMap K ℂ (b i)) = 0 ∧
      (∀ i, b i ≠ 0) ∧
      (∀ σ : K ≃ₐ[ℚ] K, ∃ e : Equiv.Perm ↥s, ∀ i, σ (b i) = b (e i)) := by
  classical
  let G := K ≃ₐ[ℚ] K
  letI : Fintype G := Fintype.ofFinite G
  let B (t : Finset G) := ∑ τ ∈ t, τ x
  let F (t : Finset G) := Complex.exp (algebraMap K ℂ (B t))
  let Z := univ.filter (fun t : Finset G => B t = 0)
  let S := univ.filter (fun t : Finset G => B t ≠ 0)
  have ht : ∑ t, F t = 0 := by
    have hp : ∏ τ : G, (1 + Complex.exp (algebraMap K ℂ (τ x))) = 0 := by
      apply prod_eq_zero (mem_univ (1 : G))
      change 1 + Complex.exp (algebraMap K ℂ x) = 0
      simp [hx]
    rw [prod_one_add, powerset_univ] at hp
    simpa only [F, B, map_sum, Complex.exp_sum] using hp
  have hz : 0 < Z.card := card_pos.mpr ⟨∅, by simp [Z, B]⟩
  refine ⟨S, Z.card, fun t => B t.val, by exact_mod_cast hz.ne', ?_, ?_, ?_⟩
  · have hZ : (∑ t ∈ Z, F t) = (Z.card : ℂ) := by
      calc
        _ = ∑ _ ∈ Z, (1 : ℂ) := sum_congr rfl fun t h => by
          simp [F, (mem_filter.mp h).2]
        _ = _ := by simp
    change ((Z.card : ℤ) : ℂ) + ∑ t : ↥S, F t.val = 0
    rw [sum_coe_sort, Int.cast_natCast, ← hZ]
    exact (sum_filter_add_sum_filter_not univ (fun t => B t = 0) F).trans ht
  · exact fun i => (mem_filter.mp i.property).2
  · intro σ
    let e := (Equiv.mulLeft (σ : G)).finsetCongr
    have he (t : Finset G) : σ (B t) = B (e t) := by
      simp only [B, e, Equiv.finsetCongr_apply, sum_map, map_sum]
      rfl
    have hs (t : Finset G) : t ∈ S ↔ e t ∈ S := by
      simp [S, ← he]
    exact ⟨e.subtypeEquiv hs, fun i => he i.val⟩

/-- A common polynomial for all the nonzero exponents, with nonzero
constant coefficient. -/
theorem common_polynomial {ι : Type} [Fintype ι] (b : ι → K) (h : ∀ i, b i ≠ 0) :
    ∃ P : ℤ[X], P.eval 0 ≠ 0 ∧ ∀ i, algebraMap K ℂ (b i) ∈ P.aroots ℂ := by
  classical
  have hal (i : ι) : IsAlgebraic ℤ (algebraMap K ℂ (b i)) :=
    ((IsFractionRing.isAlgebraic_iff ℤ ℚ K).mpr
      (Algebra.IsAlgebraic.isAlgebraic (R := ℚ) (b i))).algebraMap
  have hn (i : ι) : algebraMap K ℂ (b i) ≠ 0 := (_root_.map_ne_zero _).mpr (h i)
  choose p hp hp' using fun i => (hal i).exists_nonzero_coeff_and_aeval_eq_zero
    (mem_nonZeroDivisors_of_ne_zero (hn i))
  have hP : (∏ i, p i).eval 0 ≠ 0 := by
    rw [eval_prod]
    exact prod_ne_zero_iff.mpr fun i _ => by simpa [coeff_zero_eq_eval_zero] using hp i
  refine ⟨_, hP, fun i => mem_aroots.mpr ⟨fun h0 => hP (by rw [h0, eval_zero]), ?_⟩⟩
  rw [map_prod]
  exact prod_eq_zero (mem_univ i) (hp' i)

end LindemannWeierstrass
