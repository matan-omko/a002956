/-
Copyright (c) 2022 Yuyang Zhao. All rights reserved.
Released under Apache 2.0 license as described in the file Lindemann/LICENSE.
Authors: Yuyang Zhao

The final reduction for π is adapted from Mathlib's
Mathlib/NumberTheory/Transcendental/Lindemann/Basic.lean
(leanprover-community/mathlib4 at 5c8ad56960976888c5b34594e3854b60b45f7f8c).
Here we prove only the special case needed for π, by expanding the
product over Galois conjugates directly.
-/
import A002956.LindemannOrbit
import A002956.LindemannIntegral

namespace LindemannWeierstrass

open Polynomial

private theorem exp_ne_neg_one_aux {K : Type} [Field K] [Algebra ℚ K]
    [FiniteDimensional ℚ K] [IsGalois ℚ K] [Algebra K ℂ] (x : K) :
    Complex.exp (algebraMap K ℂ x) ≠ -1 := by
  intro hx
  obtain ⟨s, w, b, hw, he, hb, hσ⟩ := conjugate_product x hx
  obtain ⟨P, hP, hroot⟩ := common_polynomial b hb
  obtain ⟨k, hk, hInt⟩ := integral_sums b hσ
  refine no_relation (fun i => algebraMap K ℂ (b i)) w hw he P hP hroot k hk ?_
  intro g t ht
  obtain ⟨z, hz⟩ := hInt g t ht
  refine ⟨z, ?_⟩
  simpa only [map_intCast, map_mul, map_pow, map_sum, aeval_algebraMap_apply]
    using congrArg (algebraMap K ℂ) hz

/-- If the complex exponential takes the value `-1`, its argument
is transcendental. -/
theorem transcendental_of_exp_eq_neg_one {z : ℂ} (he : Complex.exp z = -1) :
    Transcendental ℚ z := by
  intro h
  let E := IntermediateField.adjoin ℚ ({z} : Set ℂ)
  have : FiniteDimensional ℚ E :=
    IntermediateField.finiteDimensional_adjoin (by simpa using h.isIntegral)
  let K := IntermediateField.normalClosure ℚ E ℂ
  have hK : IsNormalClosure ℚ E K :=
    Algebra.IsAlgebraic.isNormalClosure_normalClosure fun _ => IsAlgClosed.splits_codomain _
  have : Normal ℚ K := hK.normal
  have : IsGalois ℚ K := ⟨⟩
  have hz : z ∈ K :=
    IntermediateField.le_normalClosure E (IntermediateField.subset_adjoin ℚ _ (by simp))
  exact exp_ne_neg_one_aux (K := K) ⟨z, hz⟩ he

end LindemannWeierstrass

open Complex

theorem Real.transcendental_pi_rat : Transcendental ℚ Real.pi := by
  intro h
  have hpi : IsAlgebraic ℚ (Real.pi : ℂ) := by
    simpa only [coe_algebraMap] using h.algebraMap (A := ℂ)
  exact LindemannWeierstrass.transcendental_of_exp_eq_neg_one exp_pi_mul_I
    (hpi.mul Complex.isIntegral_rat_I.isAlgebraic)

theorem Real.transcendental_pi : Transcendental ℤ Real.pi :=
  Real.transcendental_pi_rat.restrictScalars (algebraMap ℤ ℚ).injective_int
