import SaddleRatio
import BesselLower
import Prefactors
import KernelGrowth
import A002956.ProfileRowKernel

/-! Bounds for the actual weighted zero-defect term, uniform in the divisor and pole. -/
open Real
namespace A002956.Correction
open PositiveStencil ArithmeticLaw Saddle
noncomputable section

theorem kernel_card_one {g : ℕ} (hg : 0 < g) :
    1 ≤ (Nat.card {v : Counts g // ZeroFree v} : ℝ) := by
  have hv : ZeroFree (0 : Counts g) := fun w hw _ => le_antisymm hw (fun _ => Nat.zero_le _)
  haveI : Nonempty {v : Counts g // ZeroFree v} := ⟨⟨0,hv⟩⟩
  haveI : Finite {v : Counts g // ZeroFree v} := ProfileRow.kernel_finite hg
  exact_mod_cast (show 1 ≤ Nat.card {v : Counts g // ZeroFree v} from Nat.card_pos)

private theorem split_log {n g j : ℕ} (hn : 0 < n) (hd : g ∣ n)
    (h : 24*j < g) (hp : 0 < partitions g j) (hx : 0 < center n g 0 0) :
    0 < rowWeight n g * zeroTerm n g j ∧
      log (rowWeight n g * zeroTerm n g j) = log (rowWeight n g) +
        (log (Nat.card {v : Counts g // ZeroFree v} : ℝ) +
          log (bessel g j (partitions g j) (center n g 0 0))) := by
  have hg := Nat.pos_of_dvd_of_pos hd hn
  have hw := rowWeight_pos hn hg hd
  have hc := zero_lt_one.trans_le (kernel_card_one hg)
  have hb := bessel_pos h hp hx.le
  unfold zeroTerm
  exact ⟨mul_pos hw (mul_pos hc hb), by
    rw [log_mul hw.ne' (mul_pos hc hb).ne',log_mul hc.ne' hb.ne']⟩

set_option maxHeartbeats 800000 in
theorem weighted_upper {n g j : ℕ} {C : ℝ}
    (hn : 0 < n) (hd : g ∣ n) (hg : (g:ℝ) ≤ √(n:ℝ)) (hj : 0 < j) (h : 24*j < g)
    (hk : (Nat.card {v : Counts g // ZeroFree v} : ℝ) ≤ exp (C * √(g:ℝ))) :
    rowWeight n g * zeroTerm n g j ≤ exp (-cost n g + (C+25)*√(g:ℝ) +
      5 * ((g:ℝ)^2 / √(n:ℝ)) + 5 * log (n:ℝ)) := by
  by_cases hp : 0 < partitions g j
  · obtain ⟨s,t,f,hx,hb,hr⟩ := coordinates hn hd hg hj h
    have hg0 := Nat.pos_of_dvd_of_pos hd hn
    have hk' := (Real.log_le_iff_le_exp (zero_lt_one.trans_le (kernel_card_one hg0))).mpr hk
    have hw := (abs_le.mp (weight_bounds hn hd)).2
    have he := (partition_bounds hg0 hp).2
    have hy := bessel_upper h hp hx f.ylo hb
    obtain ⟨hwpos,hwlog⟩ := split_log hn hd h hp hx
    rw [hr,PositiveStencil.order] at hy
    rw [← Real.log_le_iff_le_exp hwpos, hwlog]
    have hl := f.ylog
    rw [Real.log_sqrt (by positivity)] at hl
    have hsg : 1 ≤ √(g:ℝ) := one_le_sqrt.mpr (by exact_mod_cast hg0)
    have hln : 0 ≤ log (n:ℝ) := log_nonneg (by exact_mod_cast hn)
    have hf := f.absorb_entropy
    unfold cost
    unfold z at hf hy hl
    linarith only [hk',hw,he,hy,hl,hsg,hln,hf,f.ratio_hi]
  · simp [zeroTerm,bessel,PositiveStencil.scale,show partitions g j = 0 by omega,le_of_lt (exp_pos _)]

set_option maxHeartbeats 800000 in
theorem weighted_lower {n g : ℕ}
    (hn : 0 < n) (hd : g ∣ n) (hg : (g:ℝ) ≤ √(n:ℝ)) (h25 : 25 ≤ g) :
    exp (-cost n g - 140 - 12 * log (√(n:ℝ)) - 1152 * (√(n:ℝ) / (g:ℝ)^2) -
      24 * ((g:ℝ)^2 / √(n:ℝ))) ≤ rowWeight n g * zeroTerm n g 1 := by
  have hg0 := Nat.pos_of_dvd_of_pos hd hn
  have hp := first_partition g hg0
  have h : 24*1 < g := by omega
  obtain ⟨s,t,f,hx,hb,hr⟩ := coordinates hn hd hg (show 0 < 1 by norm_num) h
  have hw := (abs_le.mp (weight_bounds hn hd)).1
  have he := (partition_bounds hg0 hp).1
  have hy := bessel_lower h hp hx f.ylo hb
  obtain ⟨hwpos,hwlog⟩ := split_log hn hd h hp hx
  rw [hr,PositiveStencil.order] at hy
  rw [← Real.le_log_iff_exp_le hwpos,hwlog]
  have h1 : ((1:ℕ):ℝ) = 1 := by norm_num
  have hf := f.yfirst h1
  have hl := f.ylog
  have ht := f.loss h1
  have hc := log_nonneg (kernel_card_one hg0)
  have hn' := Real.log_sqrt (show 0 ≤ (n:ℝ) by positivity)
  unfold cost
  unfold z at hf hy hl ht
  linarith only [hw,he,hy,hf,hl,ht,hc,hn',f.ratio_lo h1]

end
end A002956.Correction
