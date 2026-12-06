import A002956.SecondOrderResidual
import A002956.PowerMain

namespace A002956.Leading.Principal
noncomputable def w (n : ℕ) := (n:ℝ)^(1/4:ℝ)
theorem w_pos {n : ℕ} (hn : 0<n) : 0 < w n := by unfold w; positivity
end A002956.Leading.Principal

namespace A002956.SecondOrder
open Filter Topology Asymptotics Power Finset
noncomputable section

/-- The first row of the partition series has a constant coefficient at x². -/
theorem scale_second :
    ∃ r : ℝ, (fun n => scale n / Leading.main n - 1 - r * x n ^ 2)
      =O[atTop] (fun n => x n ^ 3) := by
  obtain ⟨b,hb⟩ := frozen_partition (g:=1) one_pos 1 1
  let a : ℕ → ℕ → ℝ := fun _ => b
  have ht := Power.row_fit (P:=partitionPart) (a:=a) (g:=1) (L:=1) (K:=2)
    one_pos (by decide) hb
  have h1 : Deep.coeff 1 0 = 1 := by
    rw [Deep.coeff_nine (by decide) (by decide)]
    norm_num [moments]
  have h₀ : Power.amplitude a 1 0 = 1 := by
    have hc := hb.coeff_zero (local_limit (g:=1) one_pos)
    have hp : 0<Leading.K := by unfold Leading.K; positivity
    simp [Power.amplitude,a,hc,h1,Leading.amplitude_one,factor,hp.ne']
  have hr : Deep.row 1 partitionPart 1 = scale := by
    funext n
    simp [Deep.row,Deep.weight,h1,delta,scale,partitionPart]
  refine ⟨Power.amplitude a 1 1, ht.congr_left fun n => ?_⟩
  rw [hr]
  norm_num [piece,sum_range_succ,h₀,w_one,sub_add_eq_sub_sub]

theorem scale_estimate :
    (fun n => scale n / Leading.main n - 1) =O[atTop] (fun n => x n ^ 2) := by
  obtain ⟨r,hr⟩ := scale_second
  exact ((hr.trans_isLittleO (next_power_small 2)).isBigO.add
    ((isBigO_refl (fun n => x n ^ 2) atTop).const_mul_left r)).congr_left
      fun n => sub_add_cancel _ _

/-- Both natural denominators give the same first correction, with an
inverse square root remainder. -/
theorem first_estimate (H : ℕ → ℝ) (hH : H = scale ∨ H = Leading.main) :
    (fun n => actual n / H n - 1 - oscillation n * x n)
      =O[atTop] (fun n => x n ^ 2) := by
  obtain ⟨a,ha⟩ := exists_local
  have hm : (fun n => actual n / Leading.main n - 1 - oscillation n * x n)
      =O[atTop] (fun n => x n ^ 2) := by
    apply (ha.good 1).congr' _ Filter.EventuallyEq.rfl
    filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    rw [trunc,sum_range_succ,sum_range_one,ha.C_zero,ha.C_one hn,pow_zero,pow_one,
      normalized,one_mul,sub_add_eq_sub_sub]
  rcases hH with rfl|rfl
  · have hs := (leading_equivalents.2.1.isBigO_one ℝ).mul scale_estimate
    apply (hm.sub (hs.congr_right fun _ => one_mul _)).congr' _ Filter.EventuallyEq.rfl
    filter_upwards [(Leading.partition_limit Circle.truncation).eventually_ne one_ne_zero] with n hn
    have hp : scale n ≠ 0 := fun e => hn (by rw [e,zero_div])
    rw [mul_sub,div_mul_div_cancel₀ hp]
    ring
  · exact hm

/-- At either normalization the x² remainder remains sharp even after
subtracting an arbitrary constant multiple of x². -/
theorem first_sharp (H : ℕ → ℝ) (hH : H = scale ∨ H = Leading.main) (r : ℝ) :
    ¬ (fun n => actual n / H n - 1 - oscillation n * x n - r * x n ^ 2)
      =o[atTop] (fun n => x n ^ 2) := by
  obtain ⟨a,ha⟩ := exists_local
  have hm (s : ℝ) :
      ¬ (fun n => actual n / Leading.main n - 1 - oscillation n * x n - s * x n ^ 2)
        =o[atTop] (fun n => x n ^ 2) := by
    intro h
    apply ha.sharp 1 s
    apply h.congr' _ Filter.EventuallyEq.rfl
    filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    rw [trunc,sum_range_succ,sum_range_one,ha.C_zero,ha.C_one hn,pow_zero,pow_one,
      normalized,one_mul,sub_add_eq_sub_sub]
  rcases hH with rfl|rfl
  · intro h
    obtain ⟨d,hd⟩ := scale_second
    have hzero := leading_equivalents.2.1.sub_const 1
    rw [sub_self] at hzero
    have hb := (isLittleO_one_iff ℝ).mpr hzero
    have he := (hb.mul_isBigO scale_estimate).congr_right (fun _ => one_mul _)
    apply hm (r+d)
    apply ((h.add he).add (hd.trans_isLittleO (next_power_small 2))).congr' _
      Filter.EventuallyEq.rfl
    filter_upwards [(Leading.partition_limit Circle.truncation).eventually_ne one_ne_zero] with n hn
    have hp : scale n ≠ 0 := fun e => hn (by rw [e,zero_div])
    rw [sub_mul,mul_sub,div_mul_div_cancel₀ hp]
    ring
  · exact hm r

theorem first_limit (H : ℕ → ℝ) (hH : H = scale ∨ H = Leading.main) :
    Tendsto (fun n : ℕ => (n:ℝ)^(1/4:ℝ)*(actual n / H n - 1) - oscillation n)
      atTop (𝓝 0) := by
  apply ((first_estimate H hH).trans_isLittleO (next_power_small 1)).tendsto_div_nhds_zero.congr'
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  rw [pow_one,sub_div,mul_div_cancel_right₀ _ (show x n ≠ 0 by unfold x; positivity),
    x,one_div,div_inv_eq_mul,mul_comm]

/-- The universal first correction is the order-one canonical coefficient. -/
theorem correction :
    Tendsto (fun n : ℕ => (n:ℝ)^(1/4:ℝ)*(actual n / Leading.main n - 1)
      - (if 2∣n then (32/3:ℝ)^(1/4:ℝ) * ((n/2).totient:ℝ)/n.totient else 0))
      atTop (𝓝 0) :=
  first_limit _ (Or.inr rfl)

end
end A002956.SecondOrder

namespace A002956.Leading
open Filter Topology SecondOrder

/-- Thus the principal row has no correction of order n^(-1/4). -/
theorem principal :
    Tendsto (fun n : ℕ => (n:ℝ)^(1/4:ℝ)*(formulaRow elementaryPart 1 n / Leading.main n - 1))
      atTop (𝓝 0) := by
  have h := residual (by decide : 2∈rows)
  have hc : prefactor 2 = (32/3:ℝ)^(1/4:ℝ) := by
    rw [prefactor,show colorOrder 2+1=(5/4:ℝ) by norm_num [colorOrder],Nat.cast_ofNat]
    exact second_constant
  rw [hc,show colorOrder 2 = (1/4:ℝ) by norm_num [colorOrder]] at h
  have hh := correction.sub h
  rw [sub_zero] at hh
  apply hh.congr'
  filter_upwards with n
  rw [earlier,show rows.filter (· < 2) = {1} by decide,Finset.sum_singleton]
  ring

end A002956.Leading
