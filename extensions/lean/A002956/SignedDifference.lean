import A002956.SignedDefs
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

namespace A002956.Power
open Filter Topology Asymptotics Finset Deep.Unsum
noncomputable section

/-- In a Taylor fit, a finite limit after dividing by the last power
forces all earlier coefficients to vanish and identifies the last one. -/
theorem Fit.at_order {f a : ℕ → ℝ} {d : ℕ} {A : ℝ}
    (hf : Fit f a d) (ha : Tendsto (fun q : ℕ => f q / (1/Real.sqrt q)^d) atTop (𝓝 A)) :
    (∀ i, i < d → a i = 0) ∧ a d = A := by
  have hz : ∀ i, i < d → a i = 0 := by
    intro i hi
    have ho : f =O[atTop] (fun q : ℕ => (1/Real.sqrt q)^d) :=
      isBigO_of_div_tendsto_nhds (by
        filter_upwards [eventually_gt_atTop (0:ℕ)] with q hq
        exact fun h => ((by positivity : (0:ℝ) < (1/Real.sqrt q)^d).ne' h).elim) A ha
    have h0 : Fit f 0 (d-1) := by
      unfold Fit
      simpa [Nat.sub_add_cancel (by omega : 1 ≤ d)] using ho
    exact (hf.mono (by omega : d-1 ≤ d)).unique h0 (by omega : i ≤ d-1)
  refine ⟨hz,tendsto_nhds_unique hf.extract ?_⟩
  apply ha.congr'
  filter_upwards with q
  rw [sum_eq_zero (fun i hi => by rw [hz i (mem_range.mp hi), zero_mul]), sub_zero]

private theorem ratioW {g j q : ℕ} (hq : 0<q) :
    prefactor g q * W g j q = (1/Real.sqrt q)^j := by
  induction j with
  | zero =>
    have hp : (0:ℝ)<q := by positivity
    have hz := Descent.zpos (g*q)
    have hr := Real.rpow_pos_of_pos hp (colorOrder g)
    simp only [prefactor,W,order,Nat.cast_zero,zero_div,add_zero,Real.rpow_add hp,
      Real.rpow_one,pow_zero]
    field_simp
  | succ j ih =>
    rw [W_succ g j hq, ←mul_div_assoc,ih,pow_succ,mul_one_div]

theorem prefactor_div {g j q : ℕ} (hq : 0<q) (u : ℝ) :
    prefactor g q * u / (1/Real.sqrt q)^j = u / W g j q := by
  rw [← ratioW (g:=g) hq]
  exact mul_div_mul_left u _ (by unfold prefactor; have := Descent.zpos (g*q); positivity)

private def growth (a b x : ℝ) :=
  Real.exp (a*x / (Real.sqrt (1+x^2)+1)) / (1+x^2)^b

private theorem growth_limit (a b : ℝ) :
    Tendsto (fun q : ℕ => Real.sqrt q * (growth a b (1/Real.sqrt q) - 1))
      atTop (𝓝 (a/2)) := by
  have hi := hasDerivAt_id' (0 : ℝ)
  have hu := (hi.pow 2).const_add 1
  have hv := (hu.sqrt (by norm_num)).add_const 1
  have hw := ((hi.const_mul a).div hv (by norm_num)).exp
  have hd : HasDerivAt (growth a b) (a/2) 0 := by
    have hd := hw.div (hu.rpow_const (p:=b) (Or.inl (by norm_num))) (by norm_num)
    simp [show (1:ℝ)+1=2 by norm_num] at hd
    rw [show a*2 / 2^2 = a/2 by ring] at hd
    exact hd
  have ht : Tendsto (fun q : ℕ => 1 / Real.sqrt q) atTop (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨parameter_limit, ?_⟩
    filter_upwards [eventually_gt_atTop (0:ℕ)] with q hq
    change 1 / Real.sqrt q ≠ 0
    positivity
  have h0 : growth a b 0 = 1 := by simp [growth]
  simpa only [Function.comp_def, zero_add, h0, one_div, inv_inv, smul_eq_mul] using
    hd.tendsto_slope_zero.comp ht

private theorem growth_eq (g j : ℕ) {q : ℕ} (hq : 0<q) :
    growth (speed g) (order g j+1) (1/Real.sqrt q) = W g j (q+1)/W g j q := by
  have hp : 0 < (q:ℝ) := by positivity
  have hu : 1 + (1 / Real.sqrt q) ^ 2 = (↑(q+1 : ℕ) : ℝ) / q := by
    rw [div_pow, Real.sq_sqrt hp.le]
    push_cast
    field_simp
  have hδ : speed g * (1 / Real.sqrt q) /
      (Real.sqrt ((↑(q+1 : ℕ) : ℝ) / q) + 1) =
      speed g * Real.sqrt (↑(q+1 : ℕ)) - speed g * Real.sqrt q := by
    rw [Real.sqrt_div (by positivity),div_eq_iff (by positivity)]
    field_simp
    linear_combination speed g * Real.sq_sqrt hp.le -
      speed g * Real.sq_sqrt (by positivity : 0 ≤ (q:ℝ)+1)
  rw [growth,hu,hδ,Real.rpow_def_of_pos (by positivity),Real.log_div (by positivity) hp.ne',
    W_exp g j (Nat.succ_pos q),W_exp g j hq,←Real.exp_sub,←Real.exp_sub]
  congr 1
  ring

private theorem root_ratio :
    Tendsto (fun n : ℕ => Real.sqrt n / Real.sqrt (↑(n+1 : ℕ))) atTop (𝓝 1) := by
  have h1 := ((tendsto_natCast_atTop_atTop (R:=ℝ)).comp
    (tendsto_add_atTop_nat 1)).const_div_atTop 1
  have h := ((tendsto_const_nhds (x:=(1:ℝ))).sub h1).sqrt
  rw [sub_zero, Real.sqrt_one] at h
  apply h.congr'
  filter_upwards with n
  simp only [Function.comp_apply, ← Real.sqrt_div (Nat.cast_nonneg n)]
  congr 1
  push_cast
  field_simp

private theorem smooth_change {f : ℕ → ℝ} {j : ℕ} {A : ℝ}
    (hf : ∃ a, Fit f a (j+1))
    (ha : Tendsto (fun q : ℕ => f q / (1/Real.sqrt q)^j) atTop (𝓝 A)) :
    Tendsto (fun q : ℕ => Real.sqrt q *
      (f (q+1)/(1/Real.sqrt (↑(q+1:ℕ)))^j - f q/(1/Real.sqrt q)^j)) atTop (𝓝 0) := by
  obtain ⟨a,hf⟩ := hf
  obtain ⟨hz,he⟩ := hf.lower.at_order ha
  have ht : Tendsto (fun q : ℕ => Real.sqrt q * (f q/(1/Real.sqrt q)^j - A))
      atTop (𝓝 (a (j+1))) := by
    apply hf.extract.congr'
    filter_upwards [eventually_gt_atTop (0:ℕ)] with q hq
    rw [sum_range_succ,sum_eq_zero (fun i hi => by rw [hz i (mem_range.mp hi),zero_mul]),
      zero_add,he,pow_succ]
    field_simp
    ring
  have ht' := (root_ratio.mul (ht.comp (tendsto_add_atTop_nat 1))).sub ht
  rw [one_mul,sub_self] at ht'
  apply ht'.congr'
  filter_upwards with q
  dsimp only [Function.comp_apply]
  rw [← mul_assoc,div_mul_cancel₀ _ (by positivity : Real.sqrt (↑(q+1 : ℕ)) ≠ 0)]
  ring

/-- Every forward difference has the same additional leading multiplier.
The fitted second term cancels when comparing adjacent arguments. -/
theorem signed_difference {g : ℕ} (hg : 0<g) (j : ℕ) :
    Tendsto (fun q : ℕ => delta (partitionPart g) j q / W g j q)
      atTop (𝓝 (Leading.amplitude g * (speed g/2)^j)) := by
  induction j with
  | zero =>
    rw [pow_zero,mul_one]
    apply (Deep.partition_amplitude hg).congr'
    filter_upwards [eventually_gt_atTop (0:ℕ)] with q hq
    rw [← prefactor_div hq,pow_zero,div_one,prefactor,Real.rpow_add (by positivity : (0:ℝ)<q),
      Real.rpow_one,delta]
  | succ j ih =>
    have hd := smooth_change (j:=j) (difference_fit hg (j+1) j 0)
      (ih.congr' (by
        filter_upwards [eventually_gt_atTop (0:ℕ)] with q hq
        exact (prefactor_div hq _).symm))
    have ht := ((growth_limit (speed g) (order g j+1)).mul
      (ih.comp (tendsto_add_atTop_nat 1))).add hd
    rw [add_zero,mul_comm (speed g/2)] at ht
    rw [pow_succ,←mul_assoc]
    apply ht.congr'
    filter_upwards [eventually_gt_atTop (0:ℕ)] with q hq
    simp only [Function.comp_apply,Nat.add_zero,prefactor_div hq,prefactor_div (Nat.succ_pos q),
      growth_eq g j hq,delta, W_succ g j hq]
    have h0 := W_pos g j hq
    have h1 := W_pos g j (Nat.succ_pos q)
    field_simp
    ring

end
end A002956.Power
