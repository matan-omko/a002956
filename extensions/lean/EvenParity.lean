import EvenCancel
import Mathlib.Analysis.Asymptotics.Theta

/-! # A common sharp pointwise order for all three truncations

At each cutoff the first omitted diagonal vanishes exactly when the
cutoff is even and the input is odd. On that set the next truncation
leaves the approximation unchanged, and its next diagonal never vanishes.
-/
namespace A002956.EvenStep
open Power Finset Filter Asymptotics
noncomputable section

def order (K n : ℕ) := if Even K ∧ Odd n then K+2 else K+1

def active (A : ℕ → ℕ → ℝ) (K n : ℕ) :=
  if Even K ∧ Odd n then A (K+1) n else A K n

private theorem main_pos {n : ℕ} (hn : 0 < n) : 0 < Leading.main n := by
  have ht : 0 < (n.totient:ℝ) := by exact_mod_cast Nat.totient_pos.mpr hn
  unfold Leading.main
  positivity

private theorem normalized_theta : normalized =Θ[atTop] (fun _ => (1:ℝ)) := by
  obtain ⟨a,ha⟩ := exists_local
  have ht : (fun n => normalized n - 1) =o[atTop] (fun _ => (1:ℝ)) := by
    simpa only [Power.trunc,Nat.zero_add,sum_range_one,ha.C_zero,pow_zero,mul_one]
      using ha.good.little 0
  simpa only [Pi.add_def,sub_add_cancel] using ht.add_isTheta isTheta_rfl

private theorem to_relative {U v : ℕ → ℝ}
    (h : (fun n => normalized n - U n / Leading.main n) =Θ[atTop] v) :
    relError U =Θ[atTop] v := by
  have he : relError U =Θ[atTop] (fun n => (normalized n - U n / Leading.main n) /
      normalized n) := by
    symm
    apply IsTheta.of_norm_eventuallyEq
    filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    have hm := main_pos hn
    have ha : 0 < actual n := Nat.cast_pos.mpr (a_pos hn)
    rw [normalized,←sub_div,div_div_div_cancel_right₀ hm.ne',Real.norm_eq_abs,
      abs_div,abs_of_pos ha,relError]
  exact he.trans (by simpa only [div_one] using h.div normalized_theta)

theorem common_theta (U A : ℕ → ℕ → ℝ) (K : ℕ)
    (h₀ : (fun n => normalized n - U K n / Leading.main n - A K n * x n^(K+1))
      =O[atTop] (fun n => x n^(K+2)))
    (h₁ : (fun n => normalized n - U (K+1) n / Leading.main n - A (K+1) n * x n^(K+2))
      =O[atTop] (fun n => x n^(K+3)))
    (hp : ∀ k, Function.Periodic (A k) (period (k+1)))
    (hz : ∀ k n, A k n = 0 ↔ Even k ∧ Odd n)
    (hs : ∀ n, Even K → Odd n → U K n = U (K+1) n) :
    relError (U K) =Θ[atTop] (fun n => x n ^ order K n) := by
  have hmov : (fun n => normalized n - U K n / Leading.main n -
      active A K n * x n ^ order K n) =O[atTop] (fun n => x n ^ (order K n + 1)) := by
    obtain ⟨C,hC⟩ := h₀.bound
    obtain ⟨D,hD⟩ := h₁.bound
    apply isBigO_iff.mpr
    refine ⟨max C D,?_⟩
    filter_upwards [hC,hD] with n hc hd
    by_cases h : Even K ∧ Odd n
    · simp only [active,order,if_pos h,hs n h.1 h.2]
      exact hd.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))
    · simp only [active,order,if_neg h]
      exact hc.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
  let p := 2 * (period (K+1) * period (K+2))
  have hpos : 0 < p := Nat.mul_pos (by decide) (Nat.mul_pos (period_pos _) (period_pos _))
  have hper : Function.Periodic (active A K) p := by
    have hb : Function.Periodic (A K) p :=
      ((show Function.Periodic (A K) (period (K+1)*period (K+2)) by
          simpa only [mul_comm] using (hp K).nat_mul (period (K+2))).nat_mul 2)
    have hc : Function.Periodic (A (K+1)) p :=
      ((hp (K+1)).nat_mul (period (K+1))).nat_mul 2
    intro n
    have ho : Odd (n+p) ↔ Odd n := by simp [Nat.odd_iff,p]
    simp only [active,ho,hb n,hc n]
  have hne (n : ℕ) : active A K n ≠ 0 := by
    unfold active
    split
    · rw [ne_eq,hz]
      simp only [Nat.even_iff] at *
      omega
    · rwa [ne_eq,hz]
  have hmain : (fun n => active A K n * x n ^ order K n) =Θ[atTop]
      (fun n => x n ^ order K n) := by
    have hi : Function.Periodic (fun n => (active A K n)⁻¹) p :=
      fun n => congrArg Inv.inv (hper n)
    refine ⟨periodic_mul hpos hper _, (periodic_mul hpos hi
      (fun n => active A K n * x n ^ order K n)).congr_left ?_⟩
    exact fun n => inv_mul_cancel_left₀ (hne n) _
  apply to_relative
  simpa only [Pi.add_def,sub_add_cancel] using
    (hmov.trans_isLittleO (moving_power_small (order K))).add_isTheta hmain

theorem profile_theta {h : ℕ → ℕ} (he : ∀ g : ℕ, 0 < g → Even (h g)) (b : Bool) (K : ℕ)
    (h₀ : ProfileLaw h b K) (h₁ : ProfileLaw h b (K+1)) :
    relError (approx h b K) =Θ[atTop] (fun n => x n ^ order K n) :=
  common_theta (approx h b) (profile h b) K h₀ h₁
    (profile_periodic he b) (profile_zero_iff he b) (fun _ => skip h b)

end
end A002956.EvenStep
