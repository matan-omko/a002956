import A002956.IndividualShape

namespace A002956.Power.Specialize
open Filter Topology Finset Asymptotics
noncomputable section

/-- The analytic germ gives the same fitted coefficients as the expansion
in the discrete parameter 1/√q, with the dilation and amplitude removed. -/
theorem rescaled_fit {f : ℝ → ℝ} (hf : AnalyticAt ℝ f 0) (A w : ℝ) (d : ℕ) :
    Fit (fun q => A * f (w * (1 / Real.sqrt q)))
      (fun i => A * w^i / i.factorial * iteratedDeriv i f 0) d := by
  let p := FormalMultilinearSeries.ofScalars ℝ (fun i => iteratedDeriv i f 0 / i.factorial)
  have he (x : ℝ) : p.partialSum (d+1) x =
      ∑ i ∈ range (d+1), iteratedDeriv i f 0 / i.factorial * x^i := by
    unfold FormalMultilinearSeries.partialSum
    apply sum_congr rfl
    intro i _
    rw [FormalMultilinearSeries.apply_eq_pow_smul_coeff,smul_eq_mul,mul_comm]
    exact congrArg (· * x^i) FormalMultilinearSeries.coeff_ofScalars
  have h0 : (fun x : ℝ => f x - p.partialSum (d+1) x) =O[𝓝 0] (fun x => x^(d+1)) := by
    apply IsBigO.of_norm_right
    simpa only [p,zero_add,norm_pow] using hf.hasFPowerSeriesAt.isBigO_sub_partialSum_pow (d+1)
  have hw : Tendsto (fun q : ℕ => w * (1 / Real.sqrt q)) atTop (𝓝 0) := by
    simpa only [mul_zero] using parameter_limit.const_mul w
  have h := ((h0.comp_tendsto hw).const_mul_left A)
  have h' : (fun q : ℕ => (w*(1/Real.sqrt q))^(d+1)) =O[atTop]
      (fun q : ℕ => (1/Real.sqrt q)^(d+1)) := by
    simp only [mul_pow]
    exact isBigO_const_mul_self _ _ _
  refine (h.trans h').congr (fun q => ?_) (fun _ => rfl)
  simp only [Function.comp_apply,he,mul_sub,mul_sum,mul_pow]
  congr 1
  apply sum_congr rfl
  intro i _
  ring

def raw (g d : ℕ) (l r : ℝ) (j s : ℕ) := iteratedDeriv j (model g d s l r) 0

theorem raw_high (g d s : ℕ) : raw g d 1 0 d s = ((24*(s:ℝ)-g)/48)^d := by
  rw [raw,model_high,iteratedDeriv_exp_const_mul]
  simp

theorem raw_low (g d s : ℕ) :
    raw g d 0 1 d s = Watson.coefficient g d * d.factorial := by
  have ha := (model_jet (Rel.zero 0) (Rel.one 0) g d s d).left
  have hf : Fit (fun q => 1 * model g d s 0 1 (1 * (1 / Real.sqrt q))) (Watson.coefficient g) d := by
    unfold Fit
    simp only [model_low,one_mul,sub_self]
    exact isBigO_zero _ _
  have h := (rescaled_fit ha 1 1 d).unique hf le_rfl
  simp only [one_pow,mul_one,one_div,inv_mul_eq_div] at h
  exact (div_eq_iff (by positivity : (d.factorial:ℝ) ≠ 0)).mp h

def mix (g d : ℕ) (v : ℕ → ℝ) :=
  ∑ i ∈ range (d+1), (Deep.coeff g i:ℝ) * delta v i 0

theorem mixed_fit {g d : ℕ} {a : ℕ → ℝ} {b : ℕ → ℕ → ℝ}
    (h : ∀ s : ℕ, Fit (fun q => prefactor g q * partitionPart g (q+s))
      (fun j => a j * b j s) d) :
    Fit (localValue g d) (fun j => a j * mix g d (b j)) d := by
  have hd (i s : ℕ) : Fit (fun q => prefactor g q * delta (partitionPart g) i (q+s))
      (fun j => a j * delta (b j) i s) d := by
    induction i generalizing s with
    | zero => exact h s
    | succ i ih =>
      have ha := ih (s+1)
      have hb := ih s
      unfold Fit at *
      refine (ha.sub hb).congr (fun q => ?_) (fun q => rfl)
      simp only [delta,mul_sub,sub_mul,sum_sub_distrib,Nat.add_assoc]
      ring
  have ht := IsBigO.sum (s:=range (d+1)) (fun i _ => (hd i 0).const_mul_left (Deep.coeff g i:ℝ))
  refine ht.congr (fun q => ?_) (fun _ => rfl)
  simp only [localValue,prefactor,mix,mul_sub,sum_sub_distrib,sum_mul,mul_sum,Nat.add_zero]
  congr 1
  · exact sum_congr rfl fun i _ => by ring
  · rw [sum_comm]
    exact sum_congr rfl fun j _ => sum_congr rfl fun i _ => by ring

theorem identify {a : ℕ → ℕ → ℝ} (ha : Local a) {g : ℕ} (hg : 0<g) (d : ℕ)
    {u : ℝ} (hu : 0<u) (hm : ∀ s, AnalyticAt ℝ (model g d s (lam g*u) (u/lam g)) 0) :
    a g d = Leading.amplitude g * (u⁻¹)^d / d.factorial *
      mix g d (raw g d (lam g*u) (u/lam g) d) := by
  apply (ha g hg d).unique (mixed_fit (a:=fun i => Leading.amplitude g * (u⁻¹)^i / i.factorial)
    (b:=raw g d (lam g*u) (u/lam g)) ?_) le_rfl
  intro s
  have hh := rescaled_fit (hm s) (Leading.amplitude g) u⁻¹ d
  have he := normalize_rate hg (Deep.replace_shift (d:=d) hg s)
  unfold Fit at hh
  refine (he.add hh).congr' ?_ Filter.EventuallyEq.rfl
  filter_upwards [shape_eq hg d s,parameter_limit.eventually (scale_model hg d s hu)] with q hq hr
  unfold prefactor
  rw [mul_sub,hq,hr,sub_add_sub_cancel]
  rfl

theorem mix_spec {t : ℝ} {v w : ℕ → ℝ} (g d : ℕ) (h : ∀ s, Rel t (v s) (w s)) :
    Rel t (mix g d v) (mix g d w) := by
  have hd (i s : ℕ) : Rel t (delta v i s) (delta w i s) := by
    induction i generalizing s with
    | zero => exact h s
    | succ i ih => exact (ih (s+1)).sub (ih s)
  exact Rel.sum _ (fun i => (Rel.rat t (Deep.coeff g i)).mul (hd i 0))

end
end A002956.Power.Specialize
