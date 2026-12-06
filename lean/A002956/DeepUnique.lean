import A002956.DeepDifference
import A002956.Leading
import A002956.DeepUnsum

namespace A002956.Deep
open Elementary Descent Leading Filter Topology Asymptotics
noncomputable section

/-- The leading amplitude is nonzero for every fixed positive color count. -/
theorem partition_amplitude {g : ℕ} (hg : 0<g) :
    Tendsto (fun q : ℕ => (q:ℝ)^colorOrder g * q / Z (g*q) * partitionPart g q)
      atTop (𝓝 (amplitude g)) := by
  have hL := AllColors.leading_limit hg
  have hS := (series_limit g).comp (X_limit hg)
  have h := ((shift_limit hg 0).div hS one_ne_zero).mul hL
  rw [div_one,mul_one] at h
  apply h.congr'
  filter_upwards [hS.eventually_ne one_ne_zero,hL.eventually_ne one_ne_zero] with q hs hp
  have hne : Polar.scale g q ≠ 0 := fun e => hp (by rw [e,div_zero])
  change series g (X g q) ≠ 0 at hs
  simp only [Pi.div_apply,Function.comp_apply,Nat.add_zero,Polar.elementary_eq]
  rw [←mul_assoc,mul_div_cancel_right₀ _ hs,mul_assoc,mul_div_cancel₀ _ hne]

theorem not_small {g : ℕ} (hg : 0<g) : ¬ partitionPart g =O[atTop] unitRate g 1 := by
  intro h
  let u (q : ℕ) := (q:ℝ)^colorOrder g*q/Z (g*q)
  have hbase : Tendsto (fun n : ℕ => (n:ℝ)/Z n * partitionPart 1 n) atTop (𝓝 K) := by
    simpa [colorOrder,amplitude_one] using partition_amplitude (by decide : 0<1)
  have ht : Tendsto (fun q : ℕ => g*q) atTop atTop :=
    tendsto_atTop_mono (fun q => Nat.le_mul_of_pos_left q hg) tendsto_id
  have hs := ((hbase.comp ht).div_const (g:ℝ)).div_atTop
    ((tendsto_rpow_atTop (show (0:ℝ)<1/2 by norm_num)).comp
      (tendsto_natCast_atTop_atTop (R:=ℝ)))
  have hz : Tendsto (fun q => u q * unitRate g 1 q) atTop (𝓝 0) := by
    apply hs.congr'
    filter_upwards [eventually_gt_atTop (0:ℕ)] with q hq
    have gp : (0:ℝ)<g := by exact_mod_cast hg
    have qp : (0:ℝ)<q := by exact_mod_cast hq
    have hp := (Real.rpow_pos_of_pos qp (colorOrder g)).ne'
    simp only [Function.comp_apply,unitRate,u,Nat.cast_one,Real.rpow_add qp,Nat.cast_mul]
    rw [mul_div_assoc (g:ℝ),mul_assoc (g:ℝ),mul_div_cancel_left₀ _ gp.ne',
      mul_div_assoc ((q:ℝ)^colorOrder g),mul_assoc ((q:ℝ)^colorOrder g),
      div_mul_eq_mul_div _ _ (partitionPart 1 _)]
    field_simp
    rw [mul_left_comm (Z (g*q)) ((q:ℝ)^colorOrder g),mul_div_mul_left _ _ hp]
  have ha : 0<amplitude g := by unfold amplitude lead H; positivity
  exact ha.ne' (tendsto_nhds_unique (partition_amplitude hg)
    (((isBigO_refl u atTop).mul h).trans_tendsto hz))

end
end A002956.Deep

namespace A002956.Deep
open Filter Asymptotics Finset

theorem unit_mono (g : ℕ) {j k : ℕ} (h : j ≤ k) :
    unitRate g k =O[atTop] unitRate g j := by
  refine isBigO_iff.mpr ⟨1,?_⟩
  filter_upwards [eventually_ge_atTop (1:ℕ)] with q hq
  have hp : (1:ℝ)≤q := by exact_mod_cast hq
  have hi : (j:ℝ)≤k := by exact_mod_cast h
  simp only [unitRate,Real.norm_eq_abs,one_mul,abs_div,abs_of_nonneg (Real.rpow_nonneg
    (by positivity : (0:ℝ)≤q) _)]
  exact div_le_div_of_nonneg_left (abs_nonneg _) (by positivity)
    (Real.rpow_le_rpow_of_exponent_le hp (by linarith))

/-- A one-order saving on a forward difference descends to a one-order
saving on the original sequence by unsumming the differences. -/
theorem not_small_delta {g : ℕ}
    (hU : ∀ {k : ℕ} {f : ℕ → ℝ},
      (fun q => f (q+1)-f q) =O[atTop] unitRate g (k+1) → f =O[atTop] unitRate g k)
    (hL : ¬ partitionPart g =O[atTop] unitRate g 1) (j : ℕ) :
    ¬ delta (partitionPart g) j =O[atTop] unitRate g (j+1) := by
  induction j with
  | zero =>
    rw [show delta (partitionPart g) 0 = partitionPart g by funext q; rw [delta]]
    exact hL
  | succ j ih =>
    intro h
    apply ih
    apply hU
    simpa only [show delta (partitionPart g) (j+1) =
      (fun q => delta (partitionPart g) j (q+1)-delta (partitionPart g) j q)
      from funext fun q => by rw [delta]] using h

theorem unique_of_bounds {g d : ℕ} (hg : 0<g)
    (hU : ∀ {k : ℕ} {f : ℕ → ℝ},
      (fun q => f (q+1)-f q) =O[atTop] unitRate g (k+1) → f =O[atTop] unitRate g k)
    (hL : ¬ partitionPart g =O[atTop] unitRate g 1)
    (c : ℕ → ℚ)
    (h : (fun q => ∑ i ∈ Finset.range (d+1), (c i:ℝ)*delta (partitionPart g) i q)
      =O[atTop] unitRate g (d+1)) {j : ℕ} (hj : j ≤ d) : c j = 0 := by
  induction j using Nat.strong_induction_on with
  | h j ih =>
    by_contra he
    have hc : (c j:ℝ) ≠ 0 := by exact_mod_cast he
    let S := (range (d+1)).erase j
    let F (i q : ℕ) := (c i:ℝ)*delta (partitionPart g) i q
    have hs (i : ℕ) (hi : i ∈ S) : F i =O[atTop] unitRate g (j+1) := by
      have hn := (mem_erase.mp hi).1
      by_cases hlt : i<j
      · rw [show F i = 0 by funext q; simp [F,ih i hlt (by omega)]]
        exact isBigO_zero _ _
      · have hh : delta (partitionPart g) i =O[atTop] unitRate g i := by
          simpa only [add_zero,Int.toNat_natCast] using local_diff hg i 0
        exact (hh.trans (unit_mono g (show j+1 ≤ i by omega))).const_mul_left _
    have ht := ((h.trans (unit_mono g (Nat.succ_le_succ hj))).sub
      (IsBigO.sum hs)).const_mul_left (c j:ℝ)⁻¹
    apply not_small_delta hU hL j
    convert ht using 1
    funext q
    change _ = (c j:ℝ)⁻¹ * ((∑ i ∈ range (d+1), F i q) - ∑ i ∈ S, F i q)
    rw [← add_sum_erase _ _ (show j ∈ range (d+1) from mem_range.mpr (by omega))]
    unfold S
    rw [add_sub_cancel_right]
    exact (inv_mul_cancel_left₀ hc _).symm

end A002956.Deep

namespace A002956.Deep
open Filter Asymptotics

/-- Uniqueness of the fixed-color Newton coefficients up to any depth. -/
theorem unique {g d : ℕ} (hg : 0<g) (c : ℕ → ℚ)
    (h : (fun q => ∑ i ∈ Finset.range (d+1), (c i:ℝ)*delta (partitionPart g) i q)
      =O[atTop] unitRate g (d+1)) {j : ℕ} (hj : j ≤ d) : c j = 0 :=
  unique_of_bounds hg (fun h => unsum hg h) (not_small hg) c h hj

end A002956.Deep
