/-
Copyright (c) 2022 Yuyang Zhao. All rights reserved.
Released under Apache 2.0 license as described in the file Lindemann/LICENSE.
Authors: Yuyang Zhao

Adapted from the concluding numerical argument of Mathlib's
Mathlib/NumberTheory/Transcendental/Lindemann/Basic.lean
(leanprover-community/mathlib4 at 5c8ad56960976888c5b34594e3854b60b45f7f8c).
This specialization allows repetitions among the exponents, uses unit
weights, and takes the integrality of the power sums as a hypothesis.
-/
import Mathlib.NumberTheory.Transcendental.Lindemann.AnalyticalPart
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.Order.Floor
import Mathlib.Data.Nat.Prime.Int
import Mathlib.Data.Nat.Prime.Infinite

namespace LindemannWeierstrass

open Filter Complex Finset Polynomial
open scoped Nat

/-- In the integer relation for the proof of transcendence, a sufficiently
large prime forces a nonzero integer of absolute value less than one. -/
theorem no_relation {ι : Type} [Fintype ι] (b : ι → ℂ) (w : ℤ) (hw : w ≠ 0)
    (he : (w:ℂ) + ∑ i, Complex.exp (b i) = 0) (P : Polynomial ℤ) (hP : P.eval 0 ≠ 0)
    (hb : ∀ i, b i ∈ P.aroots ℂ) (k : ℤ) (hk : k ≠ 0)
    (hInt : ∀ (g : Polynomial ℤ) (t : ℕ), g.natDegree ≤ t →
      ∃ z : ℤ, (z : ℂ) = (k:ℂ)^t * ∑ i, Polynomial.aeval (b i) g) : False := by
  obtain ⟨c, hc'⟩ := exp_polynomial_approx P hP
  let L : ℝ := Fintype.card ι
  have small (x : ℝ) : Tendsto (fun n : ℕ => x ^ n / ((n - 1)!:ℝ)) atTop (nhds 0) := by
    rw [← tendsto_add_atTop_iff_nat 1]
    simpa [pow_succ', mul_div_assoc] using
      (FloorSemiring.tendsto_pow_div_factorial_atTop x).const_mul x
  have bound := (small (‖(k:ℂ)‖ ^ P.natDegree * c)).const_mul L
  rw [mul_zero] at bound
  obtain ⟨N,hN⟩ := eventually_atTop.mp (bound.eventually_lt_const zero_lt_one)
  obtain ⟨q,hq,hprime⟩ := Nat.exists_infinite_primes
    (max N (max (P.eval 0).natAbs (max k.natAbs w.natAbs)) + 1)
  have hq' := hN q (by omega)
  obtain ⟨n,hn,g,hg,herr⟩ := hc' q (by omega) hprime
  let t := P.natDegree * q
  have ht : g.natDegree ≤ t := by
    rw [Nat.mul_comm] at hg
    exact hg.trans (Nat.sub_le _ _)
  obtain ⟨z,hz⟩ := hInt g t ht
  have hsum : ((k ^ t * n * w + q * z : ℤ) : ℂ) =
      (k:ℂ)^t * ∑ i, (q • aeval (b i) g - n • exp (b i)) := by
    rw [sum_sub_distrib,← smul_sum,← smul_sum, nsmul_eq_mul, zsmul_eq_mul]
    push_cast
    rw [hz,eq_neg_iff_add_eq_zero.mpr he]
    ring
  have hsmall : ‖((k ^ t * n * w + q * z : ℤ) : ℂ)‖ < 1 := by
    rw [hsum,norm_mul,norm_pow]
    calc
      _ ≤ ‖(k:ℂ)‖ ^ t * ∑ _i : ι, (c^q / ((q-1)!:ℝ)) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        apply (norm_sum_le _ _).trans
        apply sum_le_sum
        intro i _
        rw [norm_sub_rev]
        exact herr (hb i)
      _ = L * ((‖(k:ℂ)‖ ^ P.natDegree * c) ^ q / ((q-1)!:ℝ)) := by
        rw [sum_const,card_univ,nsmul_eq_mul,mul_pow,← pow_mul]
        unfold L t
        ring
      _ < 1 := hq'
  rw [norm_intCast,← Int.cast_abs,← Int.cast_one,Int.cast_lt,Int.abs_lt_one_iff] at hsmall
  have hdiv : (q:ℤ) ∣ k ^ t * n * w := by
    rw [← dvd_add_left (dvd_mul_right (q:ℤ) z),hsmall]
    exact dvd_zero _
  have hp := Nat.prime_iff_prime_int.mp hprime
  have hnd {x : ℤ} (hx : x ≠ 0) (hu : x.natAbs < q) : ¬ (q:ℤ) ∣ x := by
    intro hd
    have hd' : q ∣ x.natAbs := by simpa using Int.natAbs_dvd_natAbs.mpr hd
    exact (not_le.mpr hu) (Nat.le_of_dvd (Int.natAbs_pos.mpr hx) hd')
  rcases hp.dvd_mul.mp hdiv with h | h
  · rcases hp.dvd_mul.mp h with h | h
    · exact hnd hk (by omega) (hp.dvd_of_dvd_pow h)
    · exact hn h
  · exact hnd hw (by omega) h

end LindemannWeierstrass
