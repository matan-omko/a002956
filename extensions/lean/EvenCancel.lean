import EvenProfile
import EvenRows
import A002956.SignedCancelLaurent
import A002956.Progression

/-! # Noncancellation for the even-step divisor expansion

Each positive kernel size may use a different even step. -/
namespace A002956.EvenStep
open Power Finset Power.Specialize Elementary
noncomputable section

private theorem c_trans : Transcendental ℚ c := by
  intro h
  apply Real.transcendental_pi_rat
  have hs : IsAlgebraic ℚ (Real.sqrt 24) :=
    sqrt_alg (by simpa using (isAlgebraic_nat (R:=ℚ) (A:=ℝ) 24)) (by norm_num)
  have h6 : IsAlgebraic ℚ (6:ℝ) := by simpa using (isAlgebraic_nat (R:=ℚ) (A:=ℝ) 6)
  have he : Real.pi = c * 6 * (Real.sqrt 24)⁻¹ := by
    unfold c
    field_simp
  rw [he]
  exact (h.mul h6).mul hs.inv

theorem profile_independent {h : ℕ → ℕ} (heven : ∀ g : ℕ, 0 < g → Even (h g)) (b : Bool) (K : ℕ) (v : ℕ → ℝ)
    (hv : ∀ g, IsAlgebraic ℚ (v g)) :
    (∑ g ∈ Icc 1 (K+2), profileCoeff h b K g * v g) = 0 ↔
      ∀ g ∈ Icc 1 (K+2), (K+2-g)%2=0 → v g = 0 := by
  let s := (Icc 1 (K+2)).filter fun g => (K+2-g)%2=0
  let j := fun g => (K+2-g)/2
  let r := fun g => factorRow g * v g
  let a := fun g => r g * (EvenStep.coeff (h g) (Deep.coeff g) (j g):ℝ) * ((g:ℝ)/2)^j g
  let f := fun g => if b = true ∧ 0 < j g then
    r g * (Deep.coeff g 0:ℝ) * Watson.coefficient g (j g) else 0
  have hr (t : ℝ) (g : ℕ) : Rel t (r g) (r g) :=
    Rel.alg t (((factor_alg g).mul (amplitude_alg g)).mul (hv g))
  have ha (t : ℝ) (g : ℕ) : Rel t (a g) (a g) := by
    have h : Rel t ((g:ℝ)/2) ((g:ℝ)/2) := by simpa using Rel.rat t ((g:ℚ)/2)
    exact ((hr t g).mul (Rel.rat t _)).mul (h.pow _)
  have hf (t : ℝ) (g : ℕ) : Rel t (f g) (f g) := by
    unfold f
    split
    · exact ((hr t g).mul (Rel.rat t _)).mul (watson_rat t g _)
    · exact Rel.zero t
  have hj : Set.InjOn j ↑s := by
    intro g hg h hh he
    simp only [s,mem_coe,mem_filter,mem_Icc] at hg hh
    unfold j at he
    omega
  have he : (∑ g ∈ Icc 1 (K+2), profileCoeff h b K g * v g) =
      ∑ g ∈ s, (a g*c^j g + f g*(c⁻¹)^j g) := by
    rw [show (∑ g ∈ Icc 1 (K+2), profileCoeff h b K g * v g) =
        ∑ g ∈ s, profileCoeff h b K g * v g by
      symm
      apply sum_filter_of_ne
      intro g _ h
      by_contra hp
      simp [profileCoeff,hp] at h]
    refine sum_congr rfl fun g hg => ?_
    rw [profileCoeff,if_pos (mem_filter.mp hg).2,term]
    dsimp only [a,f,r,j]
    rw [show c*(g:ℝ)/2=(g/2:ℝ)*c by ring,mul_pow,inv_pow]
    split <;> ring
  rw [he,laurent_eq_zero_iff c_trans ha hf hj (by intro i _ h; simp [f,h])]

  constructor
  · intro h₀ g hg hp
    have gp : 0 < g := (mem_Icc.mp hg).1
    have h₁ : 0 < factorRow g := by
      unfold factorRow Power.factor Leading.K Leading.amplitude Elementary.lead Elementary.H
      positivity
    have h₂ : ((g:ℝ)/2)^(j g) ≠ 0 := by positivity
    have ha₀ := (h₀ g (mem_filter.mpr ⟨hg,hp⟩)).1
    simpa only [a,r,mul_eq_zero,h₁.ne',h₂,Rat.cast_eq_zero,
      actual_ne_zero_all (heven g gp) gp, false_or, or_false] using ha₀
  · intro hv g hg
    obtain ⟨hi,hp⟩ := mem_filter.mp hg
    simp [a,f,r,hv g hi hp]

theorem profile_eq_iff {h : ℕ → ℕ} (he : ∀ g : ℕ, 0 < g → Even (h g)) (b : Bool) (K n m : ℕ) :
    profile h b K n = profile h b K m ↔
      ∀ g ∈ Icc 1 (K+2), (K+2-g)%2=0 → w g n = w g m := by
  simpa only [profile,mul_sub,sum_sub_distrib,sub_eq_zero] using
    profile_independent he b K (fun g => w g n - w g m) (fun g => (w_alg g n).sub (w_alg g m))

theorem profile_periodic {h : ℕ → ℕ} (he : ∀ g : ℕ, 0 < g → Even (h g)) (b : Bool) (K : ℕ) :
    Function.Periodic (profile h b K) (period (K+1)) := by
  intro n
  apply (profile_eq_iff he b K _ _).mpr
  intro g hg hp
  have hd : g*rad g ∣ period (K+1) := Finset.dvd_lcm (f:=fun g => g*rad g)
    (mem_filter.mpr ⟨hg,hp⟩)
  exact (w_periodic_iff (mem_Icc.mp hg).1).mpr hd n

theorem profile_zero_iff {h : ℕ → ℕ} (he : ∀ g : ℕ, 0 < g → Even (h g)) (b : Bool) (K n : ℕ) :
    profile h b K n = 0 ↔ Even K ∧ Odd n := by
  rw [profile,profile_independent he b K (fun g => w g n) (fun g => w_alg g n),
    Nat.even_iff,Nat.odd_iff]
  constructor
  · intro h
    have h₁ := mt (h 1 (mem_Icc.mpr (by omega)))
      ((w_ne_zero_iff_dvd (by decide : 0<1) n).mpr (one_dvd n))
    have hk : K%2=0 := by omega
    have h₂ : ¬2 ∣ n := fun hd => (w_ne_zero_iff_dvd (by decide : 0<2) n).mpr hd
      (h 2 (mem_Icc.mpr (by omega)) (by omega))
    omega
  · rintro ⟨hk,hn⟩ g hg hp
    have := mem_Icc.mp hg
    apply w_of_not_dvd
    intro hd
    have : 2 ∣ n := dvd_trans (show 2 ∣ g by omega) hd
    omega

end
end A002956.EvenStep
