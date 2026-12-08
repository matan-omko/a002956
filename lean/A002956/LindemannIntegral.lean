import Mathlib.FieldTheory.Galois.Basic
import Mathlib.RingTheory.DedekindDomain.IntegralClosure
import Mathlib.Tactic.Ring

namespace LindemannWeierstrass

open Polynomial Finset

/-- A common denominator clears all polynomial sums over a Galois-stable family,
with repetitions allowed. The required exponent is at most the polynomial degree. -/
theorem integral_sums {K : Type} [Field K] [Algebra ℚ K] [FiniteDimensional ℚ K]
    [IsGalois ℚ K] {ι : Type} [Fintype ι] (b : ι → K)
    (h : ∀ σ : K ≃ₐ[ℚ] K, ∃ e : Equiv.Perm ι, ∀ i, σ (b i) = b (e i)) :
    ∃ k : ℤ, k ≠ 0 ∧ ∀ (g : Polynomial ℤ) (t : ℕ), g.natDegree ≤ t →
      ∃ z : ℤ, (z : K) = (k:K)^t * ∑ i, Polynomial.aeval (b i) g := by
  classical
  obtain ⟨k, hk, hb⟩ := exists_integral_multiples ℤ ℚ (univ.image b)
  refine ⟨k, hk, fun g t ht => ?_⟩
  let x : K := (k:K)^t * ∑ i, aeval (b i) g
  have hx : IsIntegral ℤ x := by
    have hcast (a : ℤ) : IsIntegral ℤ (a : K) := by exact (isIntegral_algebraMap (A := K) (R := ℤ) (x := a))
    dsimp only [x]
    rw [mul_sum]
    refine IsIntegral.sum _ fun i _ => ?_
    have hi := hb (b i) (mem_image_of_mem b (mem_univ i))
    rw [zsmul_eq_mul] at hi
    rw [aeval_eq_sum_range, mul_sum]
    refine IsIntegral.sum _ fun j hj => ?_
    have hjt : j ≤ t := (Nat.le_of_lt_succ (mem_range.mp hj)).trans ht
    rw [zsmul_eq_mul, show (k:K)^t * ((g.coeff j : K) * (b i)^j) =
        ((g.coeff j : K) * (k:K)^(t-j)) * ((k:K)*b i)^j by
      rw [show (k:K)^t = (k:K)^(t-j) * (k:K)^j by rw [← pow_add, Nat.sub_add_cancel hjt],
        mul_pow]
      ring]
    exact ((hcast _).mul ((hcast k).pow _)).mul (hi.pow _)
  have hfix : x ∈ (⊥ : IntermediateField ℚ K) := by
    rw [← IsGalois.fixedField_fixingSubgroup (⊥ : IntermediateField ℚ K),
      IntermediateField.mem_fixedField_iff]
    intro σ _
    obtain ⟨e, he⟩ := h σ
    have hσ (i : ι) : σ (aeval (b i) g) = aeval (b (e i)) g := by
      simp only [aeval_eq_sum_range, zsmul_eq_mul, map_sum, map_mul, map_intCast, map_pow, he]
    dsimp only [x]
    rw [map_mul, map_pow, map_intCast, map_sum]
    exact congrArg ((k:K)^t * ·) ((sum_congr rfl fun i _ => hσ i).trans
      (Equiv.sum_comp e fun i => aeval (b i) g))
  obtain ⟨r, hr⟩ := IntermediateField.mem_bot.mp hfix
  rw [← hr] at hx
  have hir : IsIntegral ℤ r :=
    (isIntegral_algHom_iff (IsScalarTower.toAlgHom ℤ ℚ K)
      (IsScalarTower.toAlgHom ℤ ℚ K).injective).mp hx
  obtain ⟨z, hz⟩ := IsIntegrallyClosed.isIntegral_iff.mp hir
  refine ⟨z, ?_⟩
  change (z : K) = x
  rw [← hr, ← hz]
  simp

end LindemannWeierstrass
