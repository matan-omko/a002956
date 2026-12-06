import A002956.LowScale
import A002956.LowStable
import A002956.LowBarrier
import A002956.LowObstruction

namespace A002956.Low
open Descent Real
noncomputable section

/-- An enclosure for the normalized approximation transfers to an approximation
of the true count. The quarter budget provides spare room for multiplication. -/
theorem transfer {x a f z t : ℝ} (ha : 0<a) (hz : 0<z) (ht : 1≤t)
    (hf : |a-f| / a < 1/(4*t)) (hx : |x-f/z| ≤ (f/z)/(4*t)) :
    |a-z*x|/a < 1/t := by
  have ht' : 0<t := by linarith
  rw [div_lt_div_iff₀ ha (by positivity),one_mul] at hf
  have hf2 : f ≤ 2*a := by
    have hab := le_mul_of_one_le_right (abs_nonneg (a-f)) ht
    linarith [(abs_le.mp hab).1]
  have hz' : |f-z*x| ≤ f/(4*t) := by
    have e := mul_le_mul_of_nonneg_left hx hz.le
    rw [←abs_of_pos hz,←abs_mul,abs_of_pos hz,mul_sub,mul_div_cancel₀ _ hz.ne',
      ←mul_div_assoc,mul_div_cancel₀ _ hz.ne',abs_sub_comm] at e
    exact e
  rw [le_div_iff₀ (by positivity)] at hz'
  rw [div_lt_div_iff₀ ha ht',one_mul]
  linarith only [ha,hf,hf2,hz',mul_le_mul_of_nonneg_right (abs_sub_le a f (z*x)) ht'.le]

end
end A002956.Low
