import A002956.PowerArithmetic
import A002956.PowerCoefficients

namespace A002956.Power
open Finset
noncomputable section

theorem w_ne_zero_iff_dvd {g : ℕ} (hg : 0<g) (n : ℕ) :
    w g n ≠ 0 ↔ g∣n := by
  constructor
  · exact fun h => by_contra (fun hh => h (w_of_not_dvd hh))
  · rintro ⟨q,rfl⟩
    have h₀ := Nat.gcd_pos_of_pos_left q hg
    have h₁ := Nat.totient_pos.mpr h₀
    have h₂ := Nat.totient_pos.mpr hg
    rw [w_mul hg]; positivity

/-- At a prime power the weight distinguishes one further power of p. -/
theorem w_prime_power {p k : ℕ} (hp : p.Prime) (hk : 0<k) (n : ℕ) :
    w (p^k) n = w (p^k) 0 ↔ p^(k+1)∣n := by
  have hg := pow_pos hp.pos k
  have hs := Nat.primeFactors_prime_pow hk.ne' hp
  constructor
  · intro h
    have hd := (w_ne_zero_iff_dvd hg n).mp
      (h.symm ▸ (w_ne_zero_iff_dvd hg 0).mpr (dvd_zero _))
    obtain ⟨q,rfl⟩ := hd
    rw [pow_succ,Nat.mul_dvd_mul_iff_left hg]
    by_contra hn
    have hc := change_prime hg (p:=p) (q:=0) (by simp [hs]) (dvd_zero _) hn
      (fun ℓ hℓ hne => (hne (by simpa [hs] using hℓ)).elim)
    rw [mul_zero,zero_add] at hc
    exact hc h.symm
  · intro h
    have ht : p^k * rad (p^k) ∣ n := by simpa [rad,hs,pow_succ] using h
    simpa only [zero_add] using ((w_periodic_iff hg).mpr ht) 0

theorem w_gcd {g M : ℕ} (hg : 0<g) (hM : g*rad g ∣ M) (n : ℕ) :
    w g (n.gcd M) = w g n := by
  by_cases hn : g∣n
  · obtain ⟨q,rfl⟩ := hn
    obtain ⟨t,rfl⟩ := hM
    rw [mul_assoc,Nat.gcd_mul_left,w_factors hg,w_factors hg]
    have he : (g.gcd (q.gcd (rad g*t))).primeFactors = (g.gcd q).primeFactors := by
      ext p
      simp only [Nat.mem_primeFactors,Nat.dvd_gcd_iff,
        (Nat.gcd_pos_of_pos_left (q.gcd (rad g*t)) hg).ne',
        (Nat.gcd_pos_of_pos_left q hg).ne',ne_eq,not_false_eq_true,and_true]
      constructor
      · exact fun h => ⟨h.1,h.2.1,h.2.2.1⟩
      · intro h
        have hp := Nat.mem_primeFactors.mpr ⟨h.1,h.2.1,hg.ne'⟩
        exact ⟨h.1,h.2.1,h.2.2,dvd_mul_of_dvd_left (dvd_prod_of_mem (fun i => i) hp) _⟩
    rw [he]
  · rw [w_of_not_dvd hn,w_of_not_dvd (fun h => hn (h.trans (Nat.gcd_dvd_left _ _)))]

end
end A002956.Power

namespace A002956.Power
open Finset
noncomputable section

variable {a : ℕ → ℕ → ℝ}

/-- The positive diagonal makes the full prefix a lossless change of
coordinates from the divisibility weights to the coefficients. -/
theorem Local.prefix_eq_iff (ha : Local a) (K n m : ℕ) :
    (∀ k ≤ K, C a k n = C a k m) ↔
      ∀ g ∈ Icc 1 (K+1), w g n = w g m := by
  constructor
  · intro h g hg
    induction g using Nat.strong_induction_on with
    | h g ih =>
      obtain ⟨hl,hu⟩ := mem_Icc.mp hg
      obtain _|k := g
      · omega
      have he := sub_eq_zero.mpr (h k (by omega))
      rw [C,C,← sum_sub_distrib,sum_eq_single_of_mem (k+1) (mem_Icc.mpr ⟨hl,le_rfl⟩)] at he
      · rw [← mul_sub] at he
        exact sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_left (ha.diagonal_pos k).ne')
      · intro j hj hn
        obtain ⟨h₁,h₂⟩ := mem_Icc.mp hj
        rw [ih j (lt_of_le_of_ne h₂ hn) (mem_Icc.mpr ⟨h₁,h₂.trans hu⟩),sub_self]
  · intro h k hk
    exact sum_congr rfl (fun i hi => congrArg (weight a k i * ·)
      (h i (mem_Icc.mpr ⟨(mem_Icc.mp hi).1,(mem_Icc.mp hi).2.trans (by omega)⟩)))

/-- Only rows that meet the progression enter this lcm. -/
def visiblePeriod (K d r : ℕ) :=
  ((Icc 1 (K+1)).filter (fun g => g.gcd d ∣ r)).lcm (fun g => g*rad g)

theorem visiblePeriod_pos (K d r : ℕ) : 0 < visiblePeriod K d r := by
  apply Nat.pos_of_ne_zero
  intro h
  obtain ⟨g,hg,he⟩ := Finset.lcm_eq_zero_iff.mp h
  have gp : 0<g := (mem_Icc.mp (mem_filter.mp hg).1).1
  exact (Nat.mul_pos gp (rad_pos g)).ne' he

/-- The period is counted in progression steps, after dividing out the part
of the visible lcm supplied by the stride. -/
def affinePeriod (K d r : ℕ) :=
  visiblePeriod K d r / (visiblePeriod K d r).gcd d

theorem affinePeriod_pos (K d r : ℕ) : 0 < affinePeriod K d r := by
  have hv := visiblePeriod_pos K d r
  exact Nat.div_pos (Nat.le_of_dvd hv (Nat.gcd_dvd_left _ _)) (Nat.gcd_pos_of_pos_left d hv)

theorem affinePeriod_dvd_iff (K d r p : ℕ) :
    affinePeriod K d r ∣ p ↔ visiblePeriod K d r ∣ d*p := by
  let m := visiblePeriod K d r
  have hp : 0 < m.gcd d := Nat.gcd_pos_of_pos_left d (visiblePeriod_pos K d r)
  have hc := Nat.coprime_div_gcd_div_gcd hp
  have he : m∣d*p ↔ m / m.gcd d ∣ (d / m.gcd d)*p := by
    rw [← Nat.mul_dvd_mul_iff_left (b:=m / m.gcd d) hp,← mul_assoc,Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _),
      Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)]
  rw [he]
  exact ⟨fun h => dvd_mul_of_dvd_right h _,hc.dvd_of_dvd_mul_left⟩

/-- Exact least simultaneous period of all coefficient functions through
order K on an arbitrary arithmetic progression. -/
theorem Local.affine_common_period_iff (ha : Local a) (K d r p : ℕ) :
    (∀ k ≤ K, Function.Periodic (fun n => C a k (d*n+r)) p) ↔ affinePeriod K d r ∣ p := by
  rw [affinePeriod_dvd_iff,visiblePeriod,Finset.lcm_dvd_iff]
  constructor
  · intro h g hg
    obtain ⟨hi,hv⟩ := mem_filter.mp hg
    have gp : 0<g := (mem_Icc.mp hi).1
    refine (w_affine_periodic_iff gp d r p).mp ?_ hv
    intro n
    exact (ha.prefix_eq_iff K _ _).mp (fun k hk => h k hk n) g hi
  · intro h k hk n
    apply (ha.prefix_eq_iff K _ _).mpr _ k hk
    intro g hg
    exact (w_affine_periodic_iff (mem_Icc.mp hg).1 d r p).mpr
      (fun hv => h _ (mem_filter.mpr ⟨hg,hv⟩)) n

end
end A002956.Power
