import A002956.LowFixed
import A002956.TrimCover
import A002956.TrimDuplicates
import A002956.LowRows

namespace A002956.Trim
open Low Finset Real Descent SieveRates Euler Records Elementary
noncomputable section
variable {n : ℕ}

theorem step_marks {L n : ℕ} (M : ℕ → ℕ → ℕ → ℕ) (h : Trim.Ready L n) :
    |actual n - Deep.localSum L n| ≤ (Near.failCount n (scrap n) (heights n) : ℝ) + Deep.omitted L M n +
      Deep.duplicateBound L n (4*k n^2) (k n^3) (k n^2) (radius n) +
      (n:ℝ)^Deep.exponent n * previous n := by
  have hn := h.shape.large
  letI : NeZero n := ⟨by omega⟩
  obtain ⟨t,ht⟩ := h.numeric
  have hs : StructureAt n (scrap n) (cutoff n) (rounds n) :=
    fun _ a _ _ _ _ _ => Trim.dichotomy h.shape (Shape.geometry_of_numerics ht) a
  have hw := Deep.window_all h.large h.size h.depth
  have many := Deep.duplicate_bound (radius n) (fun d => (hw d).1) (fun d => (hw d).2)
    (fun d => radius_mem (NeZero.pos n) (mem_Icc.mp (mem_filter.mp d.property).1).1)
  have rare : missing (@Deep.read L n _) ≤ Majorant.noCore n (Near.K (heights n)) +
      Deep.omittedBound L n (Near.K (heights n)) (M n) := by
    simp only [Majorant.noCore, dif_neg (NeZero.ne n)]
    exact (Deep.missing_bound _).trans (Nat.add_le_add_left
      (Deep.omitted_le L n _ (M n) h.fits) _)
  have split := split_count hn (scrap n) (cutoff n) (rounds n) (heights n)
  rw [no_residual (m:=cutoff n) hn h.positive (rounds_ok n) hs,zero_add] at split
  have rare' := Nat.cast_le (α:=ℝ) |>.mpr (rare.trans (Nat.add_le_add_right split _))
  apply Deep.incidence.trans
  unfold Deep.omitted Deep.exponent
  push_cast at rare'
  linarith

theorem localization (h : Huge n) :
    |actual n - Deep.localSum 9 n| ≤ finiteCost 9 41600000 n + 7*(Z n/(n:ℝ)^4) := by
  have hz := zpos n
  have hr := step_marks (Low.marking 41600000) (ready (L:=9) h.large (by decide))
  have he : Z n/(n:ℝ)^10 ≤ Z n/(n:ℝ)^4 :=
    div_le_div_of_nonneg_left hz.le (pow_pos h.large.pos _)
      (pow_le_pow_right₀ h.large.one (by decide))
  have ht := Low.omitted_pointwise (L:=9) (sieve h.large).base (far h.large)
  change Deep.omitted 9 (Low.marking 41600000) n ≤ finiteCost 9 41600000 n + Z n/(n:ℝ)^4 at ht
  linarith only [hr,he,failed h.large,ht,duplicates h.large,subgroup h]

private theorem lower (h : Large n) (lo : Explicit.Lower n) : scale n ≤ 2 * actual n := by
  have hn := h.pos
  have h200 : (200:ℝ) ≤ n := by
    have he := power h (a:=1) (C:=200) (by norm_num) (by norm_num)
    rwa [rpow_one] at he
  have ht : 16 ≤ n := by exact_mod_cast (by linarith : (16:ℝ) ≤ n)
  have hb := (log_bound h).trans (rpow_le_rpow_of_exponent_le h.one
    (by norm_num : (1:ℝ)/200000≤1/2*(1/2)))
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
    unfold Explicit.Lower at lo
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

private theorem error_scale (h : Large n) (lo : Explicit.Lower n) :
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


theorem base_log (h : Huge n) : (4000000:ℝ) ≤ log n := by
  unfold Huge at h; linarith

theorem absolute (h : Huge n) {U : ℕ → ℝ} (hu : U=E ∨ U=F) :
    |actual n - U n| ≤ exp 110400 * remainderScale n := by
  have h1 : (1000000:ℝ)≤log n := by linarith [base_log h]
  have lo := partition_lower h1
  have hb := fixed_cost h1 lo
  have he := error_scale h.large lo
  have hd : |Deep.localSum 9 n - U n| ≤ exp 110100 * remainderScale n := by
    have hs := Low.rows (n:=n) (by linarith)
    rcases hu with rfl | rfl
    · exact hs.1
    · exact hs.2
  have hc : exp 110300 + 700 + exp 110100 ≤ exp 110400 := by
    have hh : 3 * exp 110300 ≤ exp 110400 := by
      rw [← le_div_iff₀ (exp_pos _), ← exp_sub]
      linarith [add_one_le_exp ((110400:ℝ)-110300)]
    linarith [add_one_le_exp 110300,exp_le_exp.mpr (by norm_num : (110100:ℝ)≤110300)]
  have hp : 0 ≤ remainderScale n := by unfold remainderScale scale rate; positivity
  linarith only [abs_sub_le (actual n) (Deep.localSum 9 n) (U n),hd,localization h,
    he,hb,mul_le_mul_of_nonneg_right hc hp]

theorem relative (h : Huge n) {U : ℕ → ℝ} (hu : U=E ∨ U=F) :
    relError U n ≤ 2 * exp 110400 / (n:ℝ)^(9/4:ℝ) := by
  have hn := h.large.pos
  have ha : 0 < actual n := Nat.cast_pos.mpr (a_pos (Nat.cast_pos.mp hn))
  have he := lower h.large (partition_lower (n:=n) (by linarith [base_log h]))
  have hab := absolute h hu
  unfold relError
  rw [div_le_iff₀ ha]
  apply hab.trans
  unfold remainderScale rate
  apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right he
    (by positivity : 0 ≤ 1/(n:ℝ)^(9/4:ℝ))) (exp_pos _).le).trans_eq
  ring

theorem slack (h : Huge n) {U : ℕ → ℝ} (hu : U=E ∨ U=F) :
    relError U n < 1 / (4*(n:ℝ)^2) := by
  have hn := h.large.pos
  have hc : 8 * exp 110400 < (n:ℝ)^(1/4:ℝ) := by
    rw [rpow_def_of_pos hn,← lt_div_iff₀ (exp_pos _),← exp_sub]
    linarith [add_one_le_exp (log n * (1/4) - 110400),base_log h]
  refine (relative h hu).trans_lt ?_
  rw [show (9/4:ℝ)=2+1/4 by norm_num,rpow_add hn,rpow_two,
    div_lt_div_iff₀ (by positivity) (by positivity)]
  linarith only [mul_lt_mul_of_pos_left hc (pow_pos hn 2)]
end
end A002956.Trim
