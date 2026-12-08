import ArithmeticWeight
import ArithmeticInfo
import Mathlib.Algebra.IsPrimePow

/-! # Totient weights as an instance of the general dictionary -/

namespace Minimax.Arithmetic
open Finset
noncomputable section

theorem w_peak {p e n : ℕ} (hp : p.Prime) (_he : 0 < e) (ha : p^e ∣ n)
    (hb : ¬p^(e+1) ∣ n) : w (p^e) n = w (p^e) (p^e) := by
  obtain ⟨k,rfl⟩ := ha
  have h : ¬p ∣ k := fun h => hb (by rw [pow_succ]; exact mul_dvd_mul_left _ h)
  have hg := pow_pos hp.pos e
  rw [w_diag hg, w_mul hg, ((hp.coprime_iff_not_dvd.mpr h).pow_left e).gcd_eq_one,
    Nat.totient_one, Nat.cast_one, mul_one]

theorem w_tail {p e n : ℕ} (hp : p.Prime) (he : 0 < e) (hb : p^(e+1) ∣ n) :
    w (p^e) n = w (p^e) 0 := by
  obtain ⟨k,rfl⟩ := hb
  have hg := pow_pos hp.pos e
  have h : ((p^e).gcd (p*k)).primeFactors = ((p^e).gcd 0).primeFactors := by
    rw [Nat.gcd_zero_right, Nat.primeFactors_prime_pow he.ne' hp]
    ext q
    rw [Nat.mem_primeFactors, mem_singleton]
    constructor
    · rintro ⟨hq,hd,_⟩
      exact (Nat.prime_dvd_prime_iff_eq hq hp).mp
        (hq.dvd_of_dvd_pow (hd.trans (Nat.gcd_dvd_left _ _)))
    · rintro rfl
      exact ⟨hp, Nat.dvd_gcd (dvd_pow_self _ he.ne') (dvd_mul_right _ _),
        (Nat.gcd_pos_of_pos_left _ hg).ne'⟩
  rw [pow_succ, mul_assoc, w_factors hg, h]
  simpa only [mul_zero] using (w_factors hg 0).symm

def dict : Dictionary where
  w := w
  one := w_one
  zero := w_of_not_dvd
  mul := w_coprime_mul
  diag := fun {g} hg => by
    rw [w_diag hg]
    have h := Nat.totient_pos.mpr hg
    positivity
  peak := w_peak
  tail := w_tail
  bounds := fun {p e} hp he => by
    have hg := pow_pos hp.pos e
    have ht : 0 < ((p^e).totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hg
    rw [w_diag hg, show w (p^e) 0 = 1/((p^e:ℕ):ℝ) by simp [w]]
    exact ⟨by positivity, one_div_lt_one_div_of_lt ht
      (by exact_mod_cast Nat.totient_lt _ (Nat.one_lt_pow he.ne' hp.one_lt))⟩

/-- Exact first-gap constant in the unnormalized totient convention. -/
theorem dict_gap {m : ℕ} (hm : 0 < m) :
    dict.infoGap m = 1 / (m.totient : ℝ) - (if m.Prime then 0 else 1/(m:ℝ)) := by
  change w m m - (if m.Prime then 0 else w m 0) = _
  rw [w_diag hm, show w m 0 = 1/(m:ℝ) by simp [w]]

end
end Minimax.Arithmetic

namespace Minimax

/-- Consecutive observations leave precisely the prime powers beyond their cutoff. -/
theorem missing_prefix (L : ℕ) :
    Missing (Set.Icc 1 L) = {m | L < m ∧ IsPrimePow m} := by
  ext m
  constructor
  · rintro ⟨p,e,hp,he,rfl,hn⟩
    exact ⟨lt_of_not_ge (fun h => hn (Or.inl ⟨pow_pos hp.pos e,h⟩)),
      (isPrimePow_nat_iff _).mpr ⟨p,e,hp,he,rfl⟩⟩
  · rintro ⟨hlt,h⟩
    obtain ⟨p,e,hp,he,rfl⟩ := (isPrimePow_nat_iff _).mp h
    refine ⟨p,e,hp,he,rfl,?_⟩
    rintro (h'|⟨_,_,h'⟩)
    · exact (not_le.mpr hlt) h'.2
    exact (not_le.mpr hlt) ((Nat.pow_le_pow_right hp.pos (Nat.le_succ _)).trans h'.2)

end Minimax
