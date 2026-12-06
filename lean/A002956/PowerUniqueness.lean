import A002956.Asymptotic

namespace A002956.Power
open Filter Asymptotics

/-- The polynomial through degree d in 1/√q approximates f with an
error bounded at the next power. -/
def Fit (f a : ℕ → ℝ) (d : ℕ) : Prop :=
  (fun q : ℕ => f q - ∑ i ∈ Finset.range (d+1), a i * (1 / Real.sqrt q)^i)
    =O[atTop] (fun q : ℕ => (1 / Real.sqrt q)^(d+1))

end A002956.Power

namespace A002956.Power
open Filter Topology Asymptotics Finset

variable {f g a b : ℕ → ℝ} {i d e : ℕ}

theorem parameter_limit : Tendsto (fun q : ℕ => 1 / Real.sqrt q) atTop (𝓝 0) := by
  simp_rw [Real.sqrt_eq_rpow]
  exact ((tendsto_rpow_atTop (show (0:ℝ)<1/2 by norm_num)).comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))).const_div_atTop _

theorem order_mono (h : d ≤ e) :
    (fun q : ℕ => (1 / Real.sqrt q)^e) =O[atTop] (fun q : ℕ => (1 / Real.sqrt q)^d) := by
  refine isBigO_iff.mpr ⟨1,?_⟩
  filter_upwards [parameter_limit.eventually (eventually_lt_nhds (by norm_num : (0:ℝ)<1))]
    with q hq
  rw [one_mul,Real.norm_of_nonneg (by positivity),Real.norm_of_nonneg (by positivity)]
  exact pow_le_pow_of_le_one (by positivity) hq.le h

theorem Fit.lower (h : Fit f a (d+1)) : Fit f a d := by
  unfold Fit at *
  have ht := (h.trans (order_mono (Nat.le_succ _))).add
    ((isBigO_refl (fun q : ℕ => (1 / Real.sqrt q)^(d+1)) atTop).const_mul_left (a (d+1)))
  refine ht.congr (fun q => ?_) (fun q => rfl)
  rw [sum_range_succ]
  ring

theorem Fit.mono (h : Fit f a e) (he : d≤e) : Fit f a d := by
  induction e,he using Nat.le_induction with
  | base => exact h
  | succ _ _ ih => exact ih h.lower

theorem Fit.transfer (h : Fit f a d)
    (he : (fun q : ℕ => f q - g q) =O[atTop] (fun q : ℕ => (1 / Real.sqrt q)^(d+1))) :
    Fit g a d := by
  unfold Fit at *
  exact (h.sub he).congr (fun q => by ring) (fun q => rfl)

/-- Coefficient extraction uses only the lower coefficients. -/
theorem Fit.extract (h : Fit f a d) :
    Tendsto (fun q : ℕ =>
      (f q - ∑ i ∈ range d, a i * (1 / Real.sqrt q)^i) / (1 / Real.sqrt q)^d)
      atTop (𝓝 (a d)) := by
  have hr : Tendsto (fun q : ℕ =>
      (1 / Real.sqrt q)^(d+1) * ((1 / Real.sqrt q)^d)⁻¹) atTop (𝓝 0) := by
    apply parameter_limit.congr'
    filter_upwards [eventually_gt_atTop (0:ℕ)] with q hq
    have hp : 0 < Real.sqrt q := by positivity
    rw [pow_succ',mul_assoc,mul_inv_cancel₀ (by positivity),mul_one]
  unfold Fit at h
  have hs := ((h.mul (isBigO_refl (fun q : ℕ => ((1 / Real.sqrt q)^d)⁻¹) atTop)).trans_tendsto
    hr).add_const (a d)
  rw [zero_add] at hs
  apply hs.congr'
  filter_upwards [eventually_gt_atTop (0:ℕ)] with q hq
  have hp : 0 < Real.sqrt q := by positivity
  rw [sum_range_succ,←sub_sub,←div_eq_mul_inv,sub_div,mul_div_cancel_right₀ _ (by positivity),
    sub_add_cancel]

theorem Fit.unique (h : Fit f a d) (h' : Fit f b d) (hi : i ≤ d) : a i = b i := by
  induction i using Nat.strong_induction_on with
  | h i ih =>
    have he (q : ℕ) : (∑ j ∈ range i, a j * (1 / Real.sqrt q)^j) =
        ∑ j ∈ range i, b j * (1 / Real.sqrt q)^j := by
      refine sum_congr rfl fun j hj => ?_
      rw [ih j (mem_range.mp hj) ((mem_range.mp hj).le.trans hi)]
    have h0 := (h.mono hi).extract
    simp_rw [he] at h0
    exact tendsto_nhds_unique h0 (h'.mono hi).extract

theorem Fit.tendsto_zeroCoeff (h : Fit f a d) : Tendsto f atTop (𝓝 (a 0)) := by
  simpa using (h.mono (Nat.zero_le d)).extract

theorem Fit.coeff_zero (h : Fit f a d) {l : ℝ} (hl : Tendsto f atTop (𝓝 l)) :
    a 0 = l := tendsto_nhds_unique h.tendsto_zeroCoeff hl

/-- A family of approximants can depend on the requested depth provided
that the change from d to e ≥ d is absorbed by the order-d remainder. -/
theorem coherent_family {f : ℕ → ℕ → ℝ}
    (h : ∀ d, ∃ a, Fit (f d) a d)
    (he : ∀ d e, d≤e → (fun q : ℕ => f e q - f d q) =O[atTop]
      (fun q : ℕ => (1 / Real.sqrt q)^(d+1))) :
    ∃ a, ∀ d, Fit (f d) a d := by
  choose A hA using h
  refine ⟨fun i => A i i,fun d => ?_⟩
  have hh (i : ℕ) (hi : i≤d) : A i i = A d i :=
    (hA i).unique (((hA d).mono hi).transfer (he i d hi)) le_rfl
  unfold Fit
  have heq (q : ℕ) : (∑ i ∈ range (d+1), A i i * (1 / Real.sqrt q)^i) =
      ∑ i ∈ range (d+1), A d i * (1 / Real.sqrt q)^i := by
    refine sum_congr rfl fun i hi => ?_
    rw [hh i (Nat.le_of_lt_succ (mem_range.mp hi))]
  simp_rw [heq]
  exact hA d

theorem coherent {f : ℕ → ℝ} (h : ∀ d, ∃ a, Fit f a d) :
    ∃ a, ∀ d, Fit f a d := by
  apply coherent_family (f:=fun _ => f) h
  intro d e _
  simp only [sub_self]
  exact isBigO_zero _ _

theorem coherent_family_unique {f : ℕ → ℕ → ℝ}
    (h : ∀ d, ∃ a, Fit (f d) a d)
    (he : ∀ d e, d≤e → (fun q : ℕ => f e q - f d q) =O[atTop]
      (fun q : ℕ => (1 / Real.sqrt q)^(d+1))) :
    ∃! a, ∀ d, Fit (f d) a d := by
  obtain ⟨a,ha⟩ := coherent_family h he
  exact ⟨a,ha,fun b hb => funext fun i => (hb i).unique (ha i) le_rfl⟩

theorem coherent_unique {f : ℕ → ℝ} (h : ∀ d, ∃ a, Fit f a d) :
    ∃! a, ∀ d, Fit f a d := by
  obtain ⟨a,ha⟩ := coherent h
  exact ⟨a,ha,fun b hb => funext fun i => (hb i).unique (ha i) le_rfl⟩

end A002956.Power

namespace A002956.Power
open Filter Asymptotics Finset
noncomputable section

/-- Forward differences preserve the expansion order if the common
normalizing factor remains evaluated at the original argument. -/
theorem fit_differences {p f : ℕ → ℝ} {d : ℕ}
    (h : ∀ s : ℕ, ∃ a, Fit (fun q => p q * f (q+s)) a d) (j s : ℕ) :
    ∃ a, Fit (fun q => p q * delta f j (q+s)) a d := by
  induction j generalizing s with
  | zero => exact h s
  | succ j ih =>
    obtain ⟨a,ha⟩ := ih (s+1)
    obtain ⟨b,hb⟩ := ih s
    unfold Fit at ha hb
    refine ⟨fun i => a i - b i, (ha.sub hb).congr (fun q => ?_) (fun q => rfl)⟩
    simp only [delta,sub_mul,sum_sub_distrib,Nat.add_assoc]
    ring

/-- Collect coefficients after taking any fixed finite linear combination.
The width of the sum and the depth of the expansion are independent. -/
theorem fit_linear_combination {p : ℕ → ℝ} {f : ℕ → ℕ → ℝ} {d : ℕ}
    (S : Finset ℕ) (c : ℕ → ℝ)
    (h : ∀ j, ∃ a, Fit (fun q => p q * f j q) a d) :
    ∃ b, Fit (fun q => p q * ∑ j ∈ S, c j * f j q) b d := by
  choose a ha using h
  unfold Fit at ha
  have ht := IsBigO.sum (s:=S) (fun j _ => (ha j).const_mul_left (c j))
  refine ⟨fun i => ∑ j ∈ S, c j * a j i, ht.congr (fun q => ?_) (fun _ => rfl)⟩
  simp only [mul_sub,sum_sub_distrib,sum_mul,mul_sum]
  congr 1
  · exact sum_congr rfl fun j _ => by ring
  · rw [sum_comm]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring

end
end A002956.Power
