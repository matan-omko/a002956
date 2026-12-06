import A002956.SharpGap
import A002956.DeepSharp
import A002956.Unconditional
import A002956.SharpFirst
import A002956.SharpTwo
import A002956.BandsConstant

namespace A002956
open Filter Topology Asymptotics Real
noncomputable section

def gapConstant : ℝ := (32/3:ℝ)^(1/4:ℝ) * (3/(2*π^2))^2 * (10395/32768)

theorem gap_pos : 0 < gapConstant := by unfold gapConstant; positivity

/-- The critical coefficient of the difference on n=2p. -/
theorem prime_separation :
    Tendsto (fun p : ℕ => ((2*p:ℕ):ℝ)^(9/4:ℝ) * ((E (2*p)-F (2*p))/Leading.main (2*p)))
      (atTop ⊓ Filter.principal {p : ℕ | Nat.Prime p}) (𝓝 gapConstant) := by
  have he : ((2:ℝ)^(9/4:ℝ)*2/Leading.K) * SharpTwo.L = gapConstant := by
    rw [gapConstant,← Leading.second_constant,SharpTwo.L,show Leading.coeff 2 0 = 1 by
      norm_num [Leading.coeff,moments],show (9:ℝ)/4=5/4+1 by norm_num,
      Real.rpow_add (by norm_num : (0:ℝ)<2),Real.rpow_one]
    ring
  rw [← he]
  exact Sharp.limit_of_two Sharp.first SharpTwo.limit

theorem prime_separation_relative :
    Tendsto (fun p : ℕ => ((2*p:ℕ):ℝ)^(9/4:ℝ) * ((E (2*p)-F (2*p))/actual (2*p)))
      (atTop ⊓ Filter.principal {p : ℕ | Nat.Prime p}) (𝓝 gapConstant) := by
  have ht : Tendsto (fun p : ℕ => 2*p) (atTop ⊓ Filter.principal {p : ℕ | Nat.Prime p}) atTop :=
    (tendsto_atTop_mono (fun n => by dsimp; omega) tendsto_id).mono_left inf_le_left
  have h := prime_separation.div (asymptotic.2.2.2.2.comp ht) one_ne_zero
  rw [div_one] at h
  apply h.congr'
  filter_upwards [ht.eventually (eventually_gt_atTop 0)] with p hp
  change 0 < 2*p at hp
  have hf : 0 < ((2*p).totient:ℝ) := by exact_mod_cast Nat.totient_pos.mpr hp
  have hm : 0 < Leading.main (2*p) := by unfold Leading.main; positivity
  simp only [Pi.div_apply, Function.comp_apply, mul_div_assoc,div_div_div_cancel_right₀ hm.ne']

/-- Joint optimality follows immediately from either individual result. -/
theorem joint_sharpness :
    (¬ (relError E =o[atTop] rate ∧ relError F =o[atTop] rate)) ∧
    (∀ α : ℝ, 9/4 < α →
      ¬ (relError E =O[atTop] (fun n : ℕ => 1/(n:ℝ)^α) ∧
         relError F =O[atTop] (fun n : ℕ => 1/(n:ℝ)^α))) := by
  exact ⟨fun h => Deep.individual_sharpness.1 h.1,
    fun α hα h => (Deep.individual_faster α hα).1 h.1⟩

end
end A002956
