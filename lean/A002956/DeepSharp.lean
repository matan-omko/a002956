import A002956.PowerCoefficients
import A002956.DeepTen
import A002956.PowerMain
import A002956.PowerOptimal
import A002956.DeepRecovery

namespace A002956.Deep
noncomputable section

/-- The leading ten-color contribution, including the totient ratio 1/4. -/
def jumpConstant :=
  ((10:ℝ)^(9/4:ℝ)*10/Leading.K/4)*(coeff 10 0:ℝ)*Leading.amplitude 10

theorem jumpConstant_pos : 0 < jumpConstant := by
  unfold jumpConstant Leading.amplitude Elementary.lead Elementary.H Leading.K
  rw [tenth_coeff]
  positivity

end
end A002956.Deep

namespace A002956.Power
open Finset
noncomputable section

/-- At the ninth quarter-power, the two progressions agree on every
contributing totient quotient except the ten-color one. -/
theorem C_nine_jump (a : ℕ → ℕ → ℝ) (t : ℕ) :
    C a 9 (2100*t+10) - C a 9 (2100*t+22) = weight a 9 10 / 4 := by
  rw [C,C,←sum_sub_distrib,sum_eq_single_of_mem 10 (by decide)]
  · have hp : w 10 (2100*t+10) = 1/4 := by
      rw [show 2100*t+10=10+2100*t by omega,
        w_periodic_of_dvd (g:=10) (by decide) (dvd_mul_of_dvd_left (by decide : 10^2 ∣ 2100) t) 10,
        w_diag (by decide),show Nat.totient 10=4 by decide]
      norm_num
    rw [hp,w_of_not_dvd (by omega : ¬10 ∣ 2100*t+22)]
    ring
  · intro g hg hn
    obtain ⟨hl,hu⟩ := mem_Icc.mp hg
    by_cases h : (9+1-g)%2=0
    · have he : g=2 ∨ g=4 ∨ g=6 ∨ g=8 := by omega
      rcases he with rfl|rfl|rfl|rfl
      · rw [show 2100*t+22 = 2100*t+10+12 by omega,
          w_periodic_of_dvd (by decide : 0<2) (by decide : 2^2∣12) (2100*t+10),sub_self]
      all_goals
        rw [w_of_not_dvd (by omega),w_of_not_dvd (by omega),mul_zero,sub_self]
    · simp only [weight,if_neg h,zero_mul,sub_self]

theorem Local.jump_eq {a : ℕ → ℕ → ℝ} (ha : Local a) :
    weight a 9 10 / 4 = Deep.jumpConstant := by
  rw [ha.diagonal 9,Deep.jumpConstant]
  change factor 10 * ((Deep.coeff 10 0:ℝ)*Leading.amplitude 10) / 4 = _
  rw [factor,show colorOrder 10 = (9:ℝ)/4 by norm_num [colorOrder],Nat.cast_ofNat,
    Real.rpow_add (by norm_num : (0:ℝ)<10),Real.rpow_one]
  ring

end
end A002956.Power

namespace A002956.Deep
open Filter Topology Asymptotics
noncomputable section

/-- The signed error on the scale of the first omitted quarter-power. -/
def signedError (f : ℕ → ℝ) (n : ℕ) :=
  (n:ℝ)^(9/4:ℝ) * ((actual n - f n) / Leading.main n)

private theorem progression (i : ℕ) :
    Tendsto (fun t : ℕ => 2*(1050*t+i)) atTop atTop :=
  tendsto_atTop_mono (fun t => by dsimp; omega) tendsto_id

private theorem normalized_eq (f : ℕ → ℝ) (n : ℕ) :
    (Power.normalized n - f n / Leading.main n) / Power.x n ^ 9 = signedError f n := by
  rw [Power.normalized, ←sub_div, Power.x, div_pow, one_pow, div_div_eq_mul_div, div_one,
    signedError, ← Real.rpow_mul_natCast (Nat.cast_nonneg n),
    show (1:ℝ)/4*↑(9:ℕ)=9/4 by norm_num, mul_comm]

/-- Comparing orders 2100t+10 and 2100t+22 removes the two-color term.
Only the former admits the ten-color term. Both approximations therefore
have the same strictly positive limiting difference of signed errors. -/
theorem progression_jump (f : ℕ → ℝ) (hf : f=E ∨ f=F) :
    Tendsto (fun t : ℕ => signedError f (2*(1050*t+5)) - signedError f (2*(1050*t+11)))
      atTop (𝓝 jumpConstant) := by
  obtain ⟨a,ha⟩ := Power.exists_local
  obtain ⟨P,hp,rfl⟩ : ∃ P, (P = partitionPart ∨ P = elementary 9) ∧ f = series 9 P := by
    rcases hf with rfl|rfl
    · exact ⟨_,Or.inl rfl,recover_E.symm⟩
    · exact ⟨_,Or.inr rfl,recover_F.symm⟩
  obtain ⟨b,hb,hr⟩ := ha.residual 8 P hp
  change b 10 0 = 0 at hb
  have hbw : Power.weight b 9 10 = 0 := by norm_num [Power.weight,Power.amplitude,hb]
  have ht : Tendsto (fun n => signedError (series 9 P) n - (Power.C a 9 n - Power.C b 9 n))
      atTop (𝓝 0) := by
    apply hr.congr'
    filter_upwards with n
    rw [← normalized_eq]
  have h := ((ht.comp (progression 5)).sub (ht.comp (progression 11))).add_const jumpConstant
  rw [sub_zero, zero_add] at h
  apply h.congr'
  filter_upwards with t
  simp only [Function.comp_apply, show 2*(1050*t+5) = 2100*t+10 by omega,
    show 2*(1050*t+11) = 2100*t+22 by omega]
  have hA := Power.C_nine_jump a t
  have hB := Power.C_nine_jump b t
  rw [ha.jump_eq] at hA
  rw [hbw,zero_div] at hB
  linear_combination hB - hA

theorem individual_sharpness :
    (¬ relError E =o[atTop] rate) ∧ (¬ relError F =o[atTop] rate) := by
  rw [← recover_E, ← recover_F]
  constructor
  · simpa only [rate,Nat.cast_ofNat,show (8:ℝ)+1=9 by norm_num] using
      Power.optimal 8 partitionPart (Or.inl rfl)
  · simpa only [rate,Nat.cast_ofNat,show (8:ℝ)+1=9 by norm_num] using
      Power.optimal 8 (elementary 9) (Or.inr rfl)

theorem individual_faster : ∀ α : ℝ, 9/4 < α →
    (¬ relError E =O[atTop] (fun n : ℕ => 1/(n:ℝ)^α)) ∧
    (¬ relError F =O[atTop] (fun n : ℕ => 1/(n:ℝ)^α)) := by
  intro α ha
  rw [← recover_E, ← recover_F]
  have h : ((↑(8:ℕ):ℝ)+1)/4 < α := by norm_num; exact ha
  exact ⟨Power.optimal_faster 8 _ (Or.inl rfl) h,Power.optimal_faster 8 _ (Or.inr rfl) h⟩

end
end A002956.Deep

namespace A002956.Power
open Finset

/-- The nine-row precision and the first omitted order share one least period. -/
theorem Local.nine_period {a : ℕ → ℕ → ℝ} (ha : Local a) {K : ℕ} (hk : K=8 ∨ K=9) (p : ℕ) :
    (∀ k ≤ K, Function.Periodic (C a k) p) ↔ 529200 ∣ p := by
  rw [ha.common_period_iff]
  have h : (Icc 1 (K+1)).lcm (fun g => g*rad g) = 529200 := by
    have h₁ : (6:ℕ).primeFactors = {2,3} := by
      rw [show 6=2*3 by decide, Nat.primeFactors_mul (by decide) (by decide),
        Nat.prime_two.primeFactors,Nat.prime_three.primeFactors]; decide
    have h₂ : (10:ℕ).primeFactors = {2,5} := by
      rw [show 10=2*5 by decide, Nat.primeFactors_mul (by decide) (by decide),
        Nat.prime_two.primeFactors, (by decide : Nat.Prime 5).primeFactors]; decide
    rcases hk with rfl|rfl
    case' inl => rw [show Icc 1 (8+1) = ({1,2,3,2^2,5,6,7,2^3,3^2} : Finset ℕ) by decide]
    case' inr => rw [show Icc 1 (9+1) = ({1,2,3,2^2,5,6,7,2^3,3^2,10} : Finset ℕ) by decide]
    all_goals
      simp only [lcm_insert,lcm_singleton,rad,Nat.primeFactors_one,
        Nat.primeFactors_pow _ (by decide : (2:ℕ)≠0),Nat.primeFactors_pow _ (by decide : (3:ℕ)≠0),
        Nat.prime_two.primeFactors,Nat.prime_three.primeFactors,(by decide : Nat.Prime 5).primeFactors,
        (by decide : Nat.Prime 7).primeFactors,h₁,h₂,prod_singleton,prod_empty]
      decide +kernel
  rw [h]

end A002956.Power
