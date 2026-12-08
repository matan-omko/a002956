import BalancedRate
import Application

/-!
# Specialization to the actual remainder of A002956

The estimates in `Estimates` are analytic hypotheses. This theorem
formalizes the implication from those bounds to the exact type.
-/
open Real Filter
open scoped Topology
noncomputable section
namespace A002956.PolarEnvelope
open Balanced

def saddle := π / √6

def scaledResidual (m n : ℕ) := X n^m * |Power.normalized n -
  ∑ k ∈ Finset.range m, Power.C Minimax.A002956Result.rows k n * Power.x n ^ k|

theorem scaledResidual_eq (m n : ℕ) :
    scaledResidual m n = (Power.x n)⁻¹ ^ m * |Power.normalized n -
    ∑ k ∈ Finset.range m, Power.C Minimax.A002956Result.rows k n * Power.x n ^ k| := by
  have hx : X n = (Power.x n)⁻¹ := by
    rw [X,Power.x,one_div,inv_inv,sqrt_eq_rpow,sqrt_eq_rpow,← Real.rpow_mul (by positivity)]
    norm_num
  rw [scaledResidual,hx]

theorem sharp_A002956 {V : ℕ → ℝ} {C K c : ℝ}
    (hC : 0 ≤ C) (hc : 0 < c) (hv : Tendsto V atTop atTop)
    (hs : ∀ᶠ n in atTop, U (V n) * V n = √(n:ℝ))
    (h : Estimates scaledResidual V (√(24*saddle)) C K c) :
    (∀ᶠ m in atTop, BddAbove (Set.range (scaledResidual m))) ∧
    Tendsto (fun m : ℕ => √(log (m:ℝ)) / m * (maxError scaledResidual m) ^ ((m:ℝ)⁻¹))
      atTop (𝓝 (1 / (exp 1 * √(48*saddle)))) := by
  have hsad : 0 < saddle := by unfold saddle; positivity
  have hl : √(typeSq (√(24*saddle))) = 1 / (exp 1 * √(48*saddle)) := by
    rw [typeSq,sqrt_div (sq_nonneg _),sqrt_sq (by positivity),exp_neg,
      show 48*saddle = 24*saddle*2 by ring,sqrt_mul (by positivity : 0 ≤ 24*saddle)]
    field_simp; ring
  rw [← hl]
  exact sharp_from_divisors (by positivity) hC hc hv hs
    (fun m n => by unfold scaledResidual X; positivity) h

/-- The large solution of V² = 2√n log V. Existence follows from
continuity on [e,∞), where U is positive and nondecreasing. -/
theorem exists_scale :
    ∃ V : ℕ → ℝ, Tendsto V atTop atTop ∧ ∀ᶠ n in atTop, U (V n) * V n = √(n:ℝ) := by
  let F (v : ℝ) := U v * v
  have hF : Tendsto F atTop atTop := U_infty.atTop_mul_atTop₀ tendsto_id
  have he : 1 < exp 1 := Real.one_lt_exp_iff.mpr zero_lt_one
  have he0 : 0 < exp 1 := exp_pos _
  have hex (n : ℕ) : ∃ v : ℝ, exp 1 ≤ v ∧ (F (exp 1) ≤ √(n:ℝ) → F v = √(n:ℝ)) := by
    by_cases hn : F (exp 1) ≤ √(n:ℝ)
    · obtain ⟨b,hb,hb'⟩ := ((eventually_ge_atTop (exp 1)).and
        (hF.eventually (eventually_ge_atTop (√(n:ℝ))))).exists
      have hi : ContinuousOn (fun v : ℝ => v) (Set.Icc (exp 1) b) := continuousOn_id
      have hl := hi.log (fun _ hx => (he0.trans_le hx.1).ne')
      have hcont : ContinuousOn F (Set.Icc (exp 1) b) :=
        (hi.div (continuousOn_const.mul hl)
          (fun _ hx => (mul_pos zero_lt_two (log_pos (he.trans_le hx.1))).ne')).mul hi
      obtain ⟨v,hv,hv'⟩ := intermediate_value_Icc hb hcont (show √(n:ℝ) ∈
        Set.Icc (F (exp 1)) (F b) from ⟨hn,hb'⟩)
      exact ⟨v,hv.1,fun _ => hv'⟩
    · exact ⟨exp 1,le_rfl,fun h => (hn h).elim⟩
  choose V hV hV' using hex
  have hr : Tendsto (fun n : ℕ => √(n:ℝ)) atTop atTop := by
    simp only [sqrt_eq_rpow]
    exact (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/2)).comp tendsto_natCast_atTop_atTop
  have hs : ∀ᶠ n in atTop, F (V n) = √(n:ℝ) := by
    filter_upwards [hr.eventually (eventually_ge_atTop (F (exp 1)))] with n hn
    exact hV' n hn
  refine ⟨V,tendsto_atTop.2 (fun x => ?_),hs⟩
  let b := max x (exp 1)
  filter_upwards [hs,hr.eventually (eventually_gt_atTop (F b))] with n hn hn'
  by_contra! hx
  have hb : V n ≤ b := hx.le.trans (le_max_left _ _)
  have hu := U_pos (he.trans_le (le_max_right x _))
  have hle : F (V n) ≤ F b :=
    mul_le_mul (U_mono (hV n) hb) hb (he0.trans_le (hV n)).le hu.le
  exact not_lt_of_ge (hn.symm.le.trans hle) hn'

def canonicalV := Classical.choose exists_scale

theorem sharp_canonical {C K c : ℝ} (hC : 0 ≤ C) (hc : 0 < c)
    (h : Estimates scaledResidual canonicalV (√(24*saddle)) C K c) :
    (∀ᶠ m in atTop, BddAbove (Set.range (scaledResidual m))) ∧
    Tendsto (fun m : ℕ => √(log (m:ℝ)) / m * (maxError scaledResidual m) ^ ((m:ℝ)⁻¹))
      atTop (𝓝 (1 / (exp 1 * √(48*saddle)))) :=
  sharp_A002956 hC hc (Classical.choose_spec exists_scale).1
    (Classical.choose_spec exists_scale).2 h

end A002956.PolarEnvelope
