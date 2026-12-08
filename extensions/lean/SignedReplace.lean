import A002956.PowerLocal

/-! # Arbitrary signed translates of the fixed-color expansion -/
open Filter Asymptotics Real
noncomputable section
namespace A002956.Power

theorem replace_signed {g : ℕ} (hg : 0 < g) (d : ℕ) (s : ℤ) :
    (fun q : ℕ => prefactor g q *
      (partitionPart g ((q:ℤ)+s).toNat - Deep.basis g d ((q:ℤ)+s).toNat)) =O[atTop]
        (fun q : ℕ => (1/Real.sqrt q)^(d+1)) := by
  let t (q : ℕ) := ((q:ℤ)+s).toNat
  let a := ((d:ℝ)+1)/2
  have ha : 0 ≤ a := by unfold a; positivity
  have ht : Tendsto t atTop atTop := by
    refine tendsto_atTop.2 fun n => ?_
    filter_upwards [eventually_ge_atTop (n+(-s).toNat)] with q hq
    unfold t; omega
  have hrate : (fun q : ℕ => 1 / (t q:ℝ)^a) =O[atTop] (fun q : ℕ => 1/(q:ℝ)^a) := by
    refine isBigO_iff.mpr ⟨(2:ℝ)^a,?_⟩
    filter_upwards [eventually_ge_atTop (2*(-s).toNat+1)] with q hq
    have hq' : (0:ℝ) < q := by exact_mod_cast (show 0 < q by omega)
    have ht' : (0:ℝ) < t q := by exact_mod_cast (show 0 < t q by unfold t; omega)
    have hhalf : (q:ℝ) ≤ 2*(t q:ℝ) := by exact_mod_cast (show q ≤ 2*t q by unfold t; omega)
    have h := rpow_le_rpow hq'.le hhalf ha
    rw [mul_rpow (by norm_num) ht'.le] at h
    rw [Real.norm_of_nonneg (by positivity),Real.norm_of_nonneg (by positivity),
      mul_one_div,div_le_div_iff₀ (by positivity) (by positivity),one_mul]
    exact h
  have hf : (fun q => partitionPart g (t q)) =O[atTop] Deep.unitRate g 0 :=
    Deep.local_diff hg 0 s
  have hp : (fun q : ℕ => partitionPart g (t q) - Deep.basis g d (t q)) =O[atTop]
      (fun q => partitionPart g (t q) / (t q:ℝ)^a) :=
    (AllColors.partition_bigO hg d).comp_tendsto ht
  apply normalize_rate hg
  apply hp.trans
  apply (hf.mul hrate).congr' _ _
  · filter_upwards with q
    simp only [mul_one_div]
  · filter_upwards [eventually_gt_atTop (0:ℕ)] with q hq
    have hq' : (0:ℝ) < q := by positivity
    simp only [Deep.unitRate,mul_one_div,Nat.cast_zero,zero_div,add_zero,Nat.cast_add,
      Nat.cast_one,rpow_add hq',div_div_eq_mul_div]
    unfold a
    ring

end A002956.Power
