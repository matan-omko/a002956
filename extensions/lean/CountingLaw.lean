import Reduction
import FromFine
import SharpApplication
import WideAggregate
import Assemble

/-! Both kinds of approximation have the same arithmetic law at small
proportional depths. The corrected estimate and the row bounds enter as
hypotheses. See Anchor for their reduction to a single reference depth. -/
namespace A002956.ArithmeticLaw
noncomputable section
open Real Filter Finset PolarEnvelope
open scoped Topology

def residual (m n : ℕ) := Power.normalized n -
    ∑ k ∈ range m, Power.C Minimax.A002956Result.rows k n * Power.x n ^ k

theorem x_inv (n : ℕ) : Power.x n = (X n)⁻¹ := by
  rw [X,Power.x,one_div,sqrt_eq_rpow,sqrt_eq_rpow,← Real.rpow_mul (by positivity)]
  norm_num

theorem application {a : ℕ → ℕ → ℝ} {C K : ℝ} {m : ℕ → ℕ}
    (h : Corrected residual a C) (ha : FineRows a K) (hm : DeepEnough C m) :
    FamilyLaw (fun n => residual (m n) n) ∧ Effective (fun n => residual (m n) n) K :=
  h.detail ha hm

theorem sharp_from_rows {a : ℕ → ℕ → ℝ} {C : ℝ} (h : Corrected residual a C) :
    (∀ᶠ m in atTop, BddAbove (Set.range (scaledResidual m))) ∧
    Tendsto (fun m : ℕ => √(log (m:ℝ)) / m * (maxError scaledResidual m) ^ ((m:ℝ)⁻¹))
      atTop (𝓝 (1 / (exp 1 * √(48*saddle)))) := by
  obtain ⟨L,K,hL,hest⟩ := h.uniform (Classical.choose_spec exists_scale).1
    (Classical.choose_spec exists_scale).2
  exact sharp_canonical hL zero_lt_one (hest 1)

def elementResidual (m : ℕ → ℕ) (h : ℕ → ℕ → ℕ) (n : ℕ) := Power.normalized n -
  EvenStep.series (h n) (m n) (Deep.elementary (m n)) n / Leading.main n

theorem elementary_application {a : ℕ → ℕ → ℝ} {C K : ℝ} {m : ℕ → ℕ}
    {h : ℕ → ℕ → ℕ} {B : ℕ} (hc : Corrected residual a C) (ha : FineRows a K)
    (hm : DeepEnough C m) (hB : 0 < B)
    (hu : DeepEnough (6144*((Real.exp 13*18)^B*(B:ℝ))) m)
    (hn : ∀ᶠ n : ℕ in atTop, 32*((B*m n:ℕ):ℝ) ≤ R n ∧
      ∀ g, 0 < g → g ≤ m n → 0 < h n g ∧ g*h n g ≤ 3*(B*m n)) :
    FamilyLaw (elementResidual m h) ∧ Effective (elementResidual m h) K := by
  obtain ⟨b,hb,hu'⟩ := hu
  apply hc.transfer ha hm (mul_pos (log_pos (by norm_num : (1:ℝ)<2)) hb)
  filter_upwards [hm.positive,hu',hn,eventually_gt_atTop 0] with n hp he hd hn'
  have hr : 0 < R n := by unfold R; positivity
  have hx : Power.x n ^ 2 * R n = 1 := by
    rw [x_inv,X,inv_pow,sq_sqrt (sqrt_nonneg _)]
    exact inv_mul_cancel₀ hr.ne'
  have hs := Power.Gevrey.bounded_elementary Minimax.A002956Result.local_rows hp hB hd.1 hd.2
  rw [Power.trunc,Nat.sub_add_cancel hp] at hs
  rw [elementResidual,residual,sub_sub_sub_cancel_left,abs_sub_comm]
  exact hs.trans (power_at_depth' hr (by rw [x_inv,X]; positivity) hx
    (by positivity) he.1 he.2)
end
end A002956.ArithmeticLaw
