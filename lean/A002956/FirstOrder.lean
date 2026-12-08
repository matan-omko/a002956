import A002956.DeepExpansion
import A002956.DeepFirst
import A002956.KernelCount

/-- For g = 1, 2 the zero-sum-free multisets are the empty multiset
and the nonzero singletons. The kernel recurrence reduces by definition. -/
theorem A002956.Deep.initial_coeff {g : ℕ} (hg : 0 < g) (hu : g ≤ 2) : coeff g 0 = 1 := by
  have h : KernelCount.compute g = some g := by interval_cases g <;> rfl
  rw [constant_coeff hg, KernelCount.certificate h, div_self (by positivity)]

namespace A002956.FirstOrder
open Filter Asymptotics Topology Descent LiftedParts Finset Elementary
noncomputable section

def quarterScale (n : ℕ) := scale n * (1/(n:ℝ)^(1/4:ℝ))

/-- The leading estimate is the first truncation of the general expansion. -/
theorem first_error (_tr : Truncation) :
    (fun n => actual n - scale n) =O[atTop] quarterScale := by
  have h := Deep.initial_coeff (g:=1) one_pos (by decide)
  have he : Deep.err 1 = quarterScale := by funext n; norm_num [Deep.err,quarterScale]
  simpa [Deep.series,Deep.row,Deep.weight,he,h,delta,partitionPart,scale]
    using (Deep.expansion 1 (by decide)).1

theorem partition_ratio (tr : Truncation) :
    Tendsto (fun n => actual n / scale n) atTop (𝓝 1) := by
  have hzero : (fun n : ℕ => 1 / (n:ℝ)^(1/4:ℝ)) =o[atTop] (fun _ => (1:ℝ)) := by
    apply (isLittleO_one_iff ℝ).mpr
    exact ((tendsto_rpow_atTop (show (0:ℝ)<1/4 by norm_num)).comp
      tendsto_natCast_atTop_atTop).const_div_atTop _
  have ht : quarterScale =o[atTop] scale := by
    simpa only [mul_one] using (isBigO_refl scale atTop).mul_isLittleO hzero
  have hlim := ((first_error tr).trans_isLittleO ht).tendsto_div_nhds_zero.add_const 1
  rw [zero_add] at hlim
  obtain ⟨l,_,hl,_,hx⟩ := ordinary tr
  apply hlim.congr'
  filter_upwards [eventually_gt_atTop (0:ℕ),hx] with n hn h
  have hp : 0<partitionPart 1 n := pos_of_mul_pos_left
    (lt_of_lt_of_le (mul_pos hl (zpos n)) h.1) (by positivity)
  have hs : 0<scale n := mul_pos (Nat.cast_pos.mpr (Nat.totient_pos.mpr hn)) hp
  rw [sub_div,div_self hs.ne',sub_add_cancel]

end
end A002956.FirstOrder
