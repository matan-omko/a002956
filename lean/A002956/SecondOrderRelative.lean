import A002956.SecondOrderResidual
import A002956.NineConstant

namespace A002956.SecondOrder
open Leading Filter Topology Finset
noncomputable section

def weight (g n : ℕ) : ℝ :=
  if g∣n then prefactor g * ((n/g).totient:ℝ)/n.totient else 0

theorem weight_bound {g n : ℕ} (_hg : 0<g) (hn : 0<n) :
    |weight g n| ≤ |prefactor g| := by
  have hw : weight g n = prefactor g * Power.w g n := by
    rw [weight, Power.w_pos_arg g hn]
    split <;> ring
  rw [hw,abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (Power.w_le _ _)

/-- The same expansion with the exact count in the denominator. -/
theorem relative_weight {g : ℕ} (hg : g∈rows) :
    Tendsto (fun n : ℕ => (n:ℝ)^colorOrder g*((actual n-earlier g n)/actual n)
      - weight g n) atTop (𝓝 0) := by
  have hl : Tendsto (fun n : ℕ => Leading.main n / actual n) atTop (𝓝 1) := by
    simpa only [inv_div,inv_one] using asymptotic.2.2.2.2.inv₀ one_ne_zero
  have hc : Tendsto (fun n => weight g n * (Leading.main n / actual n - 1))
      atTop (𝓝 0) := by
    have hh := (hl.sub_const 1).abs.const_mul |prefactor g|
    rw [sub_self,abs_zero,mul_zero] at hh
    rw [tendsto_zero_iff_abs_tendsto_zero]
    apply squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _) _ hh
    filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right (weight_bound (mem_Icc.mp hg).1 hn) (abs_nonneg _)
  have he := ((residual hg).mul hl).add hc
  rw [zero_mul,add_zero] at he
  apply he.congr'
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  have ht : (0:ℝ)<n.totient := by exact_mod_cast Nat.totient_pos.mpr hn
  have hp : 0<Leading.main n := by unfold Leading.main; positivity
  rw [weight,sub_mul,mul_assoc,div_mul_div_cancel₀ hp.ne']
  ring

/-- Explicit successive relative corrections, including the totient quotient
and its divisibility condition, at all nine orders up to and including n⁻². -/
theorem relative_residual {g : ℕ} (hg : g∈rows) :
    Tendsto (fun n : ℕ => (n:ℝ)^colorOrder g*((actual n-earlier g n)/actual n)
      - (if g∣n then (coeff g 0 * (g:ℝ)^(((g:ℝ)+2)/2) / (24:ℝ)^colorOrder g) *
        ((n/g).totient:ℝ)/n.totient else 0)) atTop (𝓝 0) := by
  simpa only [weight,prefactor,row_constant (show 0<g from (mem_Icc.mp hg).1)]
    using relative_weight hg

end
end A002956.SecondOrder
