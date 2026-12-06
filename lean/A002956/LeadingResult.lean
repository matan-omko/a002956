import A002956.FirstOrder
import A002956.PolarLeading

namespace A002956
open Filter Topology Asymptotics Elementary Descent

/-- The leading term does not need any of the signed row evaluations. -/
theorem leading_of_truncation (tr : Truncation) :
    Tendsto (fun n => actual n / Leading.main n) atTop (𝓝 1) := by
  have h := (FirstOrder.partition_ratio tr).mul (Leading.partition_limit tr)
  rw [one_mul] at h
  apply h.congr'
  obtain ⟨l,_,hl,_,hx⟩ := ordinary tr
  filter_upwards [eventually_gt_atTop (0:ℕ),hx] with n hn h
  have hp : 0<partitionPart 1 n := pos_of_mul_pos_left
    (lt_of_lt_of_le (mul_pos hl (zpos n)) h.1) (by positivity)
  have hs : 0<scale n := mul_pos (Nat.cast_pos.mpr (Nat.totient_pos.mpr hn)) hp
  rw [div_mul_div_cancel₀ hs.ne']

end A002956
