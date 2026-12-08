import Dictionary

namespace Minimax.Dictionary

/-- A unitary divisor takes either the whole prime-power block or none of it. -/
theorem unitary_split {p e a d : ℕ} (hp : p.Prime) (_he : 0 < e) (_ha : 0 < a)
    (hpa : ¬p ∣ a) (hd : d ∣ p^e*a) :
    d.Coprime (p^e*a/d) ↔ (d ∣ a ∧ d.Coprime (a/d)) ∨
      (∃ b, b ∣ a ∧ b.Coprime (a/b) ∧ d = p^e*b) := by
  have hc := (hp.coprime_iff_not_dvd.mpr hpa).pow_left e
  have hq := pow_pos hp.pos e
  constructor
  · intro h
    by_cases hpd : p ∣ d
    · have hp' := Nat.Coprime.of_dvd_left hpd h
      have hqd : p^e ∣ d := (hp'.pow_left e).dvd_of_dvd_mul_left
        (by rw [Nat.div_mul_cancel hd]; exact dvd_mul_right _ _)
      obtain ⟨b,rfl⟩ := hqd
      rw [Nat.mul_div_mul_left _ _ hq, Nat.coprime_mul_iff_left] at h
      exact Or.inr ⟨b, Nat.dvd_of_mul_dvd_mul_left hq hd,h.2,rfl⟩
    · have hd' := ((hp.coprime_iff_not_dvd.mpr hpd).pow_left e).symm.dvd_of_dvd_mul_left hd
      rw [Nat.mul_div_assoc _ hd',Nat.coprime_mul_iff_right] at h
      exact Or.inl ⟨hd',h.2⟩
  · rintro (⟨hd',h⟩|⟨b,hb,h,rfl⟩)
    · rw [Nat.mul_div_assoc _ hd',Nat.coprime_mul_iff_right]
      exact ⟨Nat.Coprime.of_dvd_left hd' hc.symm,h⟩
    · rw [Nat.mul_div_mul_left _ _ hq,Nat.coprime_mul_iff_left]
      exact ⟨Nat.Coprime.of_dvd_right (Nat.div_dvd_of_dvd hb) hc,h⟩

end Minimax.Dictionary
