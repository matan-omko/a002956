import A002956.ExplicitFixed
import A002956.ExplicitDuplicates

namespace A002956.Explicit
open Real Elementary SieveRates Euler LiftedParts Descent Finset
noncomputable section
variable {n : ℕ}

/-- All exceptional terms outside a fixed rectangle are now explicit. -/
theorem localization (h : Huge n) :
    |actual n - Deep.localSum 9 n| ≤ DeepTail.finiteCost 9 41600000 n + 7*(Z n/(n:ℝ)^4) := by
  have hz := zpos n
  have hr := local_bound h
  rw [Certificate.radiusAt,Nat.cast_one,one_mul,Deep.remainder] at hr
  have he : Z n/(n:ℝ)^10 ≤ Z n/(n:ℝ)^4 :=
    div_le_div_of_nonneg_left hz.le (pow_pos h.large.pos _)
      (pow_le_pow_right₀ h.large.one (by decide))
  linarith only [hr,he,failed h.large,tail h.large,duplicates h.large]

def Lower (n : ℕ) := Z n ≤ 100 * (n:ℝ) * partitionPart 1 n

private theorem lower (h : Large n) (lo : Lower n) : scale n ≤ 2 * actual n := by
  have hn := h.pos
  have h200 : (200:ℝ) ≤ n := by
    have he := power h (a:=1) (C:=200) (by norm_num) (by norm_num)
    rwa [rpow_one] at he
  have ht : 16 ≤ n := by exact_mod_cast (by linarith : (16:ℝ) ≤ n)
  have hb := (log_bound h).trans (rpow_le_rpow_of_exponent_le h.one
    (by norm_num : (1:ℝ)/1000000≤1/2*(1/2)))
  rw [rpow_mul hn.le,←sqrt_eq_rpow,←sqrt_eq_rpow] at hb
  have hh := Effective.lower_power_of_log (d:=1) ht (by
    unfold Large at h
    push_cast
    linarith)
  have he : π*√(2*(n:ℝ)/3) = c*√n := by
    rw [show 2*(n:ℝ)/3 = 24*(n:ℝ)/6^2 by ring,Real.sqrt_div (by positivity),
      Real.sqrt_sq (by norm_num),Real.sqrt_mul (by norm_num)]
    unfold c
    ring
  have f : Leading.main n ≤ 100 * scale n := by
    rw [Leading.main,he,div_le_iff₀ (by positivity)]
    change (n.totient:ℝ)*Z n ≤ _
    unfold Lower at lo
    have hs : 1 ≤ 4*√(3:ℝ) := by linarith [one_le_sqrt.mpr (by norm_num : (1:ℝ)≤3)]
    calc
      _ ≤ (n.totient:ℝ) * (100 * n * partitionPart 1 n) :=
        mul_le_mul_of_nonneg_left lo (by positivity)
      _ = 100*scale n * (1*n) := by unfold scale partitionPart; ring
      _ ≤ _ := by have hr : 0≤scale n := by unfold scale; positivity
                  gcongr
  have hscale : 0≤scale n := by unfold scale; positivity
  have hd : Leading.main n / (n:ℝ) ≤ scale n / 2 :=
    (div_le_iff₀ hn).mpr (by nlinarith [mul_le_mul_of_nonneg_left h200 hscale])
  rw [pow_one] at hh
  change scale n - Leading.main n / (n:ℝ) ≤ actual n at hh
  linarith

private theorem error_scale (h : Large n) (lo : Lower n) :
    Z n / (n:ℝ)^4 ≤ 100 * remainderScale n := by
  have hn := h.pos
  have ht : 1 ≤ (n.totient:ℝ) := by exact_mod_cast Nat.totient_pos.mpr (Nat.cast_pos.mp hn)
  have hs : partitionPart 1 n ≤ scale n :=
    le_mul_of_one_le_left (by unfold partitionPart; positivity) ht
  have he : (n:ℝ)^(9/4:ℝ) ≤ (n:ℝ)^3 := by
    rw [← Real.rpow_natCast]
    exact rpow_le_rpow_of_exponent_le h.one (by norm_num)
  have hz := zpos n
  rw [remainderScale,rate,← mul_assoc,← mul_div_assoc,mul_one,
    div_le_div_iff₀ (by positivity) (by positivity)]
  calc
    _ ≤ (100*n*partitionPart 1 n) * (n:ℝ)^3 := mul_le_mul lo he
      (by positivity) (by unfold partitionPart; positivity)
    _ = 100 * partitionPart 1 n * (n:ℝ)^4 := by ring
    _ ≤ _ := by gcongr

/-- Local error test on the nine retained rows, for either supplied formula. -/
def Rows (U : ℕ → ℝ) (n : ℕ) :=
  |Deep.localSum 9 n - U n| ≤ H * remainderScale n

theorem absolute (h : Huge n) (lo : Lower n) (sh : Shift n)
    {U : ℕ → ℝ} (hu : Rows U n) :
    |actual n - U n| ≤ (H^4+H+700)*remainderScale n := by
  unfold Rows at hu
  linarith only [abs_sub_le (actual n) (Deep.localSum 9 n) (U n),hu,localization h,
    error_scale h.large lo,finite_cost h.large sh]

def Range (n : ℕ) := (10:ℝ)^32 ≤ log (n:ℝ)

theorem Range.huge (h : Range n) : Huge n := by unfold Range at h; unfold Huge; linarith

private theorem absorb (h : Range n) : 2*(H^4+H+700) < (n:ℝ)^(1/4:ℝ) := by
  have h1 : 1 ≤ H := by linarith [hlarge]
  have h4 := le_self_pow₀ h1 (by decide : (4:ℕ)≠0)
  have hm : 2*(H^4+H+700) ≤ H^5 := by
    rw [pow_succ H 4]
    nlinarith only [hlarge,h4,mul_le_mul_of_nonneg_right
      (show 6 ≤ H by linarith [hlarge]) (by positivity : 0≤H^4)]
  apply hm.trans_lt
  rw [H,← exp_nat_mul,rpow_def_of_pos h.huge.large.pos,exp_lt_exp]
  unfold Range at h
  push_cast
  linarith

theorem strict (h : Range n) (lo : Lower n) (sh : Shift n)
    {U : ℕ → ℝ} (hu : Rows U n) : relError U n < 1/(n:ℝ)^2 := by
  have hn := h.huge.large.pos
  have ha : 0 < actual n := Nat.cast_pos.mpr (a_pos (Nat.cast_pos.mp hn))
  have hab := absolute h.huge lo sh hu
  let B := H^4+H+700
  have hp := hpos
  have hs := mul_le_mul_of_nonneg_left (lower h.huge.large lo) (by unfold B; positivity : 0≤B)
  have hh : B*scale n < (n:ℝ)^(1/4:ℝ)*actual n := by
    apply hs.trans_lt
    rw [←mul_assoc,mul_comm B]
    exact mul_lt_mul_of_pos_right (absorb h) ha
  change |actual n - U n| ≤ B * (scale n * (1/(n:ℝ)^(9/4:ℝ))) at hab
  rw [←mul_assoc,←mul_div_assoc,mul_one,le_div_iff₀ (by positivity),
    show (9/4:ℝ)=2+1/4 by norm_num,rpow_add hn,rpow_two,←mul_assoc] at hab
  rw [relError,div_lt_div_iff₀ ha (by positivity),one_mul]
  exact (mul_lt_mul_iff_of_pos_right (rpow_pos_of_pos hn (1/4:ℝ))).mp
    ((hab.trans_lt hh).trans_eq (mul_comm _ _))

theorem both (h : Range n) (lo : Lower n) (sh : Shift n) (he : Rows E n) (hf : Rows F n) :
    relError E n < 1/(n:ℝ)^2 ∧ relError F n < 1/(n:ℝ)^2 :=
  ⟨strict h lo sh he,strict h lo sh hf⟩

end
end A002956.Explicit
