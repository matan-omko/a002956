import A002956.SignedCancelLaurent
import A002956.SignedDefs
import A002956.Progression

/-! # Exact arithmetic support of the two leading errors

The missing differences supply distinct nonnegative powers of c. The missing
Watson terms supply distinct negative powers. Their coefficients are algebraic. -/
namespace A002956.Power
open Finset Specialize Elementary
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

/-- The constant Newton coefficient is positive for every kernel size. -/
theorem signed_const_ne {g : ℕ} (hg : 0 < g) : Deep.coeff g 0 ≠ 0 := by
  obtain ⟨a,ha⟩ := exists_local
  have h := ha.diagonal_pos (g-1)
  rw [ha.diagonal,Nat.sub_add_cancel hg] at h
  intro he
  simp [he] at h

/-- In the elementary formula the first missing Watson term can keep a
row visible even if the corresponding Newton coefficient vanishes. -/
def signedActive (b : Bool) (K g : ℕ) : Prop :=
  (K+2-g)%2=0 ∧
    (Deep.coeff g ((K+2-g)/2) ≠ 0 ∨
      b = true ∧ 0 < (K+2-g)/2 ∧ Watson.coefficient g ((K+2-g)/2) ≠ 0)

theorem signed_independent (b : Bool) (K : ℕ) (v : ℕ → ℝ)
    (hv : ∀ g, IsAlgebraic ℚ (v g)) :
    (∑ g ∈ Icc 1 (K+2), signedCoeff b K g * v g) = 0 ↔
      ∀ g ∈ Icc 1 (K+2), signedActive b K g → v g = 0 := by
  let s := (Icc 1 (K+2)).filter fun g => (K+2-g)%2=0
  let j := fun g => (K+2-g)/2
  let r := fun g => signedFactor g * v g
  let a := fun g => r g * (Deep.coeff g (j g):ℝ) * ((g:ℝ)/2)^j g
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
  have he : (∑ g ∈ Icc 1 (K+2), signedCoeff b K g * v g) =
      ∑ g ∈ s, (a g*c^j g + f g*(c⁻¹)^j g) := by
    rw [show (∑ g ∈ Icc 1 (K+2), signedCoeff b K g * v g) =
        ∑ g ∈ s, signedCoeff b K g * v g by
      symm
      apply sum_filter_of_ne
      intro g _ h
      by_contra hp
      simp [signedCoeff,hp] at h]
    refine sum_congr rfl fun g hg => ?_
    rw [signedCoeff,if_pos (mem_filter.mp hg).2,signedTerm]
    dsimp only [a,f,r,j]
    rw [show c*(g:ℝ)/2=(g/2:ℝ)*c by ring,mul_pow,inv_pow]
    split <;> ring
  rw [he,laurent_eq_zero_iff c_trans ha hf hj (by intro i _ h; simp [f,h])]
  have equiv (g : ℕ) (hg : g ∈ Icc 1 (K+2)) (hpar : (K+2-g)%2=0) :
      (a g = 0 ∧ f g = 0) ↔ (signedActive b K g → v g = 0) := by
    have gp : 0 < g := (mem_Icc.mp hg).1
    have h₁ : 0 < signedFactor g := by
      unfold signedFactor factor Leading.K Leading.amplitude Elementary.lead Elementary.H
      positivity
    have h₂ : ((g:ℝ)/2)^(j g) ≠ 0 := by positivity
    have hc := signed_const_ne gp
    simp only [a,f,r,signedActive,hpar,true_and,← show (K+2-g)/2 = j g from rfl]
    split <;> simp_all only [mul_eq_zero,h₁.ne',Rat.cast_eq_zero,hc,not_false_eq_true,
      false_or,or_false,h₂,not_true_eq_false] <;> tauto
  exact ⟨fun h g hg hp => (equiv g hg hp.1).mp (h g (mem_filter.mpr ⟨hg,hp.1⟩)) hp,
    fun h g hg => (equiv g (mem_filter.mp hg).1 (mem_filter.mp hg).2).mpr
      (h g (mem_filter.mp hg).1)⟩

theorem signedCoeff_ne_iff (b : Bool) (K : ℕ) {g : ℕ} (hg : g ∈ Icc 1 (K+2)) :
    signedCoeff b K g ≠ 0 ↔ signedActive b K g := by
  have h := signed_independent b K (fun i => if i=g then 1 else 0) (by
    intro i; dsimp only; split
    · exact isAlgebraic_one
    · exact isAlgebraic_zero)
  simp only [mul_ite,mul_one,mul_zero,sum_ite_eq',if_pos hg] at h
  constructor
  · intro hn
    refine Classical.byContradiction fun hp => ?_
    apply hn
    exact h.mpr fun i _ hi => if_neg (by rintro rfl; contradiction)
  · intro h₁ h₂
    simpa using h.mp h₂ g hg h₁

theorem signedProfile_eq_iff (b : Bool) (K n m : ℕ) :
    signedProfile b K n = signedProfile b K m ↔
      ∀ g ∈ Icc 1 (K+2), signedActive b K g → w g n = w g m := by
  simpa only [signedProfile,mul_sub,sum_sub_distrib,sub_eq_zero] using
    signed_independent b K (fun g => w g n - w g m) (fun g => (w_alg g n).sub (w_alg g m))

theorem signedProfile_zero_iff (b : Bool) (K n : ℕ) :
    signedProfile b K n = 0 ↔
      ∀ g ∈ Icc 1 (K+2), signedActive b K g → ¬g ∣ n := by
  rw [signedProfile,signed_independent b K _ (fun g => w_alg g n)]
  exact ⟨fun h g hg ha hd => (w_ne_zero_iff_dvd (mem_Icc.mp hg).1 n).mpr hd (h g hg ha),
    fun h g hg ha => w_of_not_dvd (h g hg ha)⟩

open scoped Classical in
def signedPeriod (b : Bool) (K : ℕ) : ℕ :=
  ((Icc 1 (K+2)).filter (signedActive b K)).lcm fun g => g*rad g

theorem signedProfile_periodic_iff (b : Bool) (K p : ℕ) :
    Function.Periodic (signedProfile b K) p ↔ signedPeriod b K ∣ p := by
  rw [signedPeriod,Finset.lcm_dvd_iff]
  simp only [mem_filter,and_imp]
  constructor
  · exact fun h g hg ha => (w_periodic_iff (mem_Icc.mp hg).1).mp fun n =>
      (signedProfile_eq_iff b K _ _).mp (h n) g hg ha
  · exact fun h n => (signedProfile_eq_iff b K _ _).mpr fun g hg ha =>
      ((w_periodic_iff (mem_Icc.mp hg).1).mpr (h _ hg ha)) n

theorem signedActive_elementary {K g : ℕ} (he : Even K) (hg : g ∈ Icc 1 (K+2)) :
    signedActive true K g ↔ Even g := by
  obtain ⟨gp,gu⟩ := mem_Icc.mp hg
  rw [Nat.even_iff] at he ⊢
  refine ⟨fun h => by have := h.1; omega, fun h => ⟨by omega,?_⟩⟩
  by_cases h₁ : (K+2-g)/2=0
  · exact Or.inl (h₁.symm ▸ signed_const_ne gp)
  · refine Or.inr ⟨rfl,by omega,fun hz => ?_⟩
    have ho := ((AllColors.coefficient_zero_iff _ _).mp hz).1
    rw [Nat.odd_iff] at ho
    omega

/-- On every even order the elementary error has the full parity-compatible
period and vanishes exactly on odd inputs. -/
theorem signedProfile_elementary_even {K : ℕ} (he : Even K) (n : ℕ) :
    signedProfile true K n = 0 ↔ Odd n := by
  rw [signedProfile_zero_iff,Nat.odd_iff]
  constructor
  · intro h
    have hi : 2 ∈ Icc 1 (K+2) := mem_Icc.mpr ⟨by decide,by omega⟩
    have hh := h 2 hi ((signedActive_elementary he hi).mpr (by decide))
    omega
  · intro h g hg ha hd
    have h₂ : Even n := ((signedActive_elementary he hg).mp ha).trans_dvd hd
    rw [Nat.even_iff] at h₂
    omega

theorem signedPeriod_elementary_even {K : ℕ} (he : Even K) :
    signedPeriod true K = period (K+1) := by
  unfold signedPeriod period
  congr 1
  ext g
  simp only [mem_filter]
  refine and_congr_right fun hg => ?_
  rw [signedActive_elementary he hg,Nat.even_iff]
  rw [Nat.even_iff] at he
  have := (mem_Icc.mp hg).2
  omega

theorem signedProfile_ne_of_odd {K : ℕ} (ho : Odd K)
    (hc : Deep.coeff 1 ((K+1)/2) ≠ 0) (b : Bool) (n : ℕ) : signedProfile b K n ≠ 0 := by
  intro h
  apply (signedProfile_zero_iff b K n).mp h 1 (mem_Icc.mpr ⟨by decide,by omega⟩) _ (one_dvd n)
  rw [Nat.odd_iff] at ho
  exact ⟨by omega,Or.inl (by simpa using hc)⟩


/-- The single divisor 1 decides whether the leading error is everywhere nonzero. -/
theorem signedProfile_nowhere_zero_iff (b : Bool) (K : ℕ) :
    (∀ n, signedProfile b K n ≠ 0) ↔ Odd K ∧ Deep.coeff 1 ((K+1)/2) ≠ 0 := by
  refine ⟨fun h => ?_, fun h n => signedProfile_ne_of_odd h.1 h.2 b n⟩
  have ha : signedActive b K 1 := by
    refine Classical.byContradiction fun hn => h 1 ((signedProfile_zero_iff b K 1).mpr ?_)
    intro g _ ht hd
    exact hn (Nat.dvd_one.mp hd ▸ ht)
  rw [signedActive,show K+2-1 = K+1 by omega] at ha
  rw [Nat.odd_iff]
  refine ⟨by have := ha.1; omega,?_⟩
  rcases ha.2 with hc | ⟨_,hp,hne⟩
  · exact hc
  have hu : (K+1)/2 ≤ 1 := by
    by_contra! h'
    exact hne ((AllColors.coefficient_zero_iff _ _).mpr ⟨by decide,h'⟩)
  rw [show (K+1)/2 = 1 by omega,Deep.linear_coeff (by decide)]
  exact one_ne_zero

/-- At even K the partition error has exactly the odd zero set precisely
when the second row is active. -/
theorem signedProfile_partition_even_iff {K : ℕ} (he : Even K) :
    (∀ n, signedProfile false K n = 0 ↔ Odd n) ↔ Deep.coeff 2 (K/2) ≠ 0 := by
  rw [Nat.even_iff] at he
  constructor
  · intro h hc
    have h₂ : signedProfile false K 2 = 0 := by
      rw [signedProfile_zero_iff]
      intro g hg ha hd
      have hu := Nat.le_of_dvd (by decide : 0<2) hd
      have hl := (mem_Icc.mp hg).1
      have hp := ha.1
      have hg2 : g = 2 := by omega
      subst g
      simp [signedActive,hc] at ha
    exact (by decide : ¬ Odd 2) ((h 2).mp h₂)
  · intro hc n
    rw [signedProfile_zero_iff,Nat.odd_iff]
    constructor
    · intro h
      have ha : signedActive false K 2 := by simp [signedActive,hc,he]
      have := h 2 (mem_Icc.mpr ⟨by decide,by omega⟩) ha
      omega
    · intro h g hgi ha hd
      have hle := (mem_Icc.mp hgi).2
      have hg : Even g := by rw [Nat.even_iff]; have := ha.1; omega
      have hh := Nat.even_iff.mp (hg.trans_dvd hd)
      omega

end
end A002956.Power
