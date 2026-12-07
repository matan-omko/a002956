import A002956.SignPrimes.PNT.Consequences
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Ratios of distinct large primes

The prime number theorem supplies a prime in each sufficiently large
multiplicative interval. Choose the first prime after the threshold for
the current error tolerance. The strict lower endpoint for the second
prime keeps the primes distinct even when the target ratio is one.
-/

open Filter Topology

namespace A002956

theorem prime_ratio_sequences (t : ℝ) (ht : 1 ≤ t) :
    ∃ p q : ℕ → ℕ, Tendsto p atTop atTop ∧ Tendsto q atTop atTop ∧
      (∀ᶠ i in atTop, (p i).Prime ∧ (q i).Prime ∧ p i ≠ q i) ∧
      Tendsto (fun i => (q i : ℝ) / p i) atTop (𝓝 t) := by
  have step (i : ℕ) : ∃ p q : ℕ, i ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧
      t ≤ (q : ℝ) / p ∧ (q : ℝ) / p ≤ (1 + 1 / ((i : ℝ) + 1)) * t := by
    obtain ⟨x, hx⟩ := eventually_atTop.1
      (prime_between (ε := 1 / ((i : ℝ) + 1)) (by positivity))
    obtain ⟨m, hm⟩ := exists_nat_gt x
    obtain ⟨p, hmp, hp⟩ := Nat.exists_infinite_primes (max m i)
    have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
    have hpt : (p : ℝ) ≤ t * p := le_mul_of_one_le_left hp0.le ht
    have hmx : x ≤ t * p :=
      hm.le.trans ((Nat.cast_le.mpr (le_of_max_le_left hmp)).trans hpt)
    obtain ⟨q, hq, hqlo, hqhi⟩ := hx (t * p) hmx
    have hpq : p < q := by exact_mod_cast hpt.trans_lt hqlo
    refine ⟨p, q, le_of_max_le_right hmp, hpq, hp, hq,
      (le_div_iff₀ hp0).2 hqlo.le, (div_le_iff₀ hp0).2 ?_⟩
    rw [mul_assoc]
    exact hqhi.le
  choose p q hlow hpq hp hq hlo hhi using step
  have hpt : Tendsto p atTop atTop := tendsto_atTop_mono hlow tendsto_id
  refine ⟨p, q, hpt, tendsto_atTop_mono (fun i => (hpq i).le) hpt,
    Eventually.of_forall (fun i => ⟨hp i, hq i, (hpq i).ne⟩), ?_⟩
  have hu : Tendsto (fun i : ℕ => (1 + 1 / ((i : ℝ) + 1)) * t) atTop (𝓝 t) := by
    simpa using (tendsto_one_div_add_atTop_nhds_zero_nat.const_add (1 : ℝ)).mul_const t
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hu hlo hhi

end A002956
