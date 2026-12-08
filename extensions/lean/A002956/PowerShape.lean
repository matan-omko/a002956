import A002956.DeepExpansion
import A002956.Leading
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic

namespace A002956.Power
open Elementary Finset
noncomputable section

/-- The shifted quantity T(g,q+s) divided by q at x = 1/√q. -/
def R (g s : ℕ) (x : ℝ) := 24+(24*(s:ℝ)-g)*x^2

/-- Rationalizing the difference of the two exponential arguments removes
the apparent singularity at the origin. -/
def gap (g s : ℕ) (x : ℝ) :=
  H g * (24*(s:ℝ)-g)*x / (Real.sqrt (R g s x) + Real.sqrt 24)

/-- Normalized shifted partition expansion in the variable x = 1/√q. -/
def shape (g d s : ℕ) (x : ℝ) :=
  lead g * (1/R g s x)^B g * Real.exp (gap g s x) *
    ∑ h ∈ range (d+1), Watson.coefficient g h * (x/(H g * Real.sqrt (R g s x)))^h

end
end A002956.Power

namespace A002956.Power
open Elementary Descent Filter Real Finset
noncomputable section

theorem shape_zero (g d s : ℕ) : shape g d s 0 = Leading.amplitude g := by
  simp [shape,gap,R,Leading.amplitude,Finset.sum_range_succ',Watson.coefficient_zero]

theorem R_eq {q : ℕ} (hq : 0<q) (g s : ℕ) :
    R g s (1 / Real.sqrt q) = T g (q+s) / (q:ℝ) := by
  have hp : (0:ℝ)<q := by exact_mod_cast hq
  rw [R,T,div_pow,Real.sq_sqrt hp.le,Nat.cast_add]
  field_simp
  ring

theorem X_eq {q : ℕ} (hq : 0<q) (g s : ℕ) :
    X g (q+s) = H g * Real.sqrt (R g s (1 / Real.sqrt q)) * Real.sqrt q := by
  have hp : (0:ℝ)<q := by exact_mod_cast hq
  rw [R_eq hq,mul_assoc,← Real.sqrt_mul' _ hp.le,div_mul_cancel₀ _ hp.ne',
    X,H,Real.sqrt_mul (Nat.cast_nonneg g)]
  ring

theorem gap_eq {g q : ℕ} (hg : 0<g) (hq : g≤q) (s : ℕ) :
    gap g s (1/Real.sqrt q) = X g (q+s) - c*Real.sqrt (g*q:ℕ) := by
  have qp := hg.trans_le hq
  have hp : (0:ℝ)<q := by exact_mod_cast qp
  have ht : 0<T g (q+s) := by
    rw [T,Nat.cast_add]
    linarith [show (g:ℝ)≤q by exact_mod_cast hq, Nat.cast_nonneg (α:=ℝ) s]
  let u := Real.sqrt (R g s (1/Real.sqrt q))
  let v := Real.sqrt 24
  have hu : 0≤u := Real.sqrt_nonneg _
  have hv : 0<v := by unfold v; positivity
  have hs : 0≤R g s (1/Real.sqrt q) := by rw [R_eq qp]; positivity
  have hc : c*Real.sqrt (g*q:ℕ) = H g*v*Real.sqrt q := by
    rw [c,H,Nat.cast_mul,Real.sqrt_mul (Nat.cast_nonneg g)]
    unfold v
    ring
  have hh : (u-v)*(u+v) = (24*(s:ℝ)-g)*(1/Real.sqrt q)^2 := by
    rw [mul_comm,← sq_sub_sq]
    unfold u v
    rw [Real.sq_sqrt hs,Real.sq_sqrt (by norm_num : (0:ℝ)≤24),R]
    ring
  rw [gap,X_eq qp,hc]
  change H g * (24*(s:ℝ)-g)*(1/Real.sqrt q)/(u+v) =
    H g*u*Real.sqrt q - H g*v*Real.sqrt q
  rw [div_eq_iff (by positivity : u+v≠0)]
  calc
    _ = H g * Real.sqrt q * ((24*(s:ℝ)-g)*(1/Real.sqrt q)^2) := by
      field_simp
      linear_combination -(H g * (24*(s:ℝ)-g)) * Real.sq_sqrt hp.le
    _ = _ := by rw [←hh]; ring

theorem scaled_factor {g q : ℕ} (hg : 0<g) (hq : g≤q) (s : ℕ) :
    (q:ℝ)^(colorOrder g+1) / Z (g*q) * Polar.scale g (q+s) =
    lead g * (1/R g s (1/Real.sqrt q))^B g * exp (gap g s (1/Real.sqrt q)) := by
  have gp : (0:ℝ)<g := by exact_mod_cast hg
  have qp : (0:ℝ)<q := by exact_mod_cast hg.trans_le hq
  have ht : 0<T g (q+s) := by
    rw [T,Nat.cast_add]
    linarith [show (g:ℝ)≤q by exact_mod_cast hq, Nat.cast_nonneg (α:=ℝ) s]
  have hpow : Real.sqrt (2*π*X g (q+s)) =
      Real.sqrt (2*π*H g) * T g (q+s) ^ (1/4:ℝ) := by
    rw [show X g (q+s) = H g * Real.sqrt (T g (q+s)) by
          unfold X H; rw [Real.sqrt_mul gp.le]; ring,← mul_assoc,
          Real.sqrt_mul (show 0≤2*π*H g by unfold H; positivity)]
    congr 1
    rw [Real.sqrt_eq_rpow,Real.sqrt_eq_rpow,← Real.rpow_mul ht.le]
    norm_num
  have hb : T g (q+s)^B g = T g (q+s)^A g*T g (q+s)^(1/4:ℝ) := by
    rw [show B g = A g+1/4 by unfold B A colorOrder; ring,Real.rpow_add ht]
  rw [gap_eq hg hq,Real.exp_sub,R_eq (hg.trans_le hq),one_div,inv_div,
    Polar.scale,hpow,lead,Real.div_rpow gp.le ht.le,Real.div_rpow qp.le ht.le,hb,Z,B]
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring

theorem shape_eq_of_le {g q : ℕ} (hg : 0<g) (hq : g≤q) (d s : ℕ) :
    (q:ℝ)^(colorOrder g+1) / Descent.Z (g*q) *
      Deep.basis g d (q+s) = shape g d s (1 / Real.sqrt q) := by
  rw [Deep.basis,←mul_assoc,scaled_factor hg hq,shape,Watson.series]
  congr 1
  apply sum_congr rfl
  intro h _
  rw [X_eq (hg.trans_le hq),div_pow,one_div]
  simp only [div_eq_mul_inv,mul_pow,mul_inv_rev,inv_pow]

theorem shape_eq {g : ℕ} (hg : 0<g) (d s : ℕ) :
    ∀ᶠ q : ℕ in atTop, (q:ℝ)^(colorOrder g+1) / Descent.Z (g*q) *
      Deep.basis g d (q+s) = shape g d s (1 / Real.sqrt q) := by
  exact (eventually_ge_atTop g).mono fun _ hq => shape_eq_of_le hg hq d s

end
end A002956.Power

namespace A002956.Power
open Filter Topology Asymptotics Finset
noncomputable section

/-- One sequence of Taylor coefficients works simultaneously at all orders. -/
theorem analytic_expansion {f : ℝ → ℝ} (hf : AnalyticAt ℝ f 0) :
    ∃ a : ℕ → ℝ, a 0 = f 0 ∧ ∀ d : ℕ,
      (fun x : ℝ => f x - ∑ i ∈ range (d+1), a i * x^i) =O[𝓝 0]
      (fun x : ℝ => x^(d+1)) := by
  obtain ⟨p,hp⟩ := hf
  refine ⟨p.coeff,hp.coeff_zero (fun _ => 1),?_⟩
  intro d
  have he (x : ℝ) : p.partialSum (d+1) x = ∑ i ∈ range (d+1), p.coeff i * x^i := by
    unfold FormalMultilinearSeries.partialSum
    apply sum_congr rfl
    intro i _
    rw [FormalMultilinearSeries.apply_eq_pow_smul_coeff,smul_eq_mul,mul_comm]
  apply Asymptotics.IsBigO.of_norm_right
  simpa only [he,zero_add,norm_pow] using hp.isBigO_sub_partialSum_pow (d+1)

theorem inv_sqrt_limit :
    Tendsto (fun q : ℕ => (1:ℝ) / Real.sqrt q) atTop (𝓝 0) := by
  have h : Tendsto Real.sqrt atTop atTop := by
    simpa only [funext Real.sqrt_eq_rpow] using
      (tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/2))
  exact (h.comp (tendsto_natCast_atTop_atTop (R:=ℝ))).const_div_atTop 1

theorem analytic_taylor {f : ℝ → ℝ} (hf : AnalyticAt ℝ f 0) :
    ∃ a : ℕ → ℝ, a 0 = f 0 ∧ ∀ d : ℕ,
      (fun q : ℕ => f (1 / Real.sqrt q) -
        ∑ i ∈ range (d+1), a i * (1 / Real.sqrt q)^i) =O[atTop]
      (fun q : ℕ => (1 / Real.sqrt q)^(d+1)) := by
  obtain ⟨a,ha,h⟩ := analytic_expansion hf
  exact ⟨a,ha,fun d => (h d).comp_tendsto inv_sqrt_limit⟩

theorem analytic_power {f : ℝ → ℝ} (hf : AnalyticAt ℝ f 0)
    (h : 0 < f 0) (a : ℝ) : AnalyticAt ℝ (fun x => f x ^ a) 0 := by
  have hp : AnalyticAt ℝ (fun x => Real.exp (Real.log (f x) * a)) 0 :=
    ((hf.log h).fun_mul analyticAt_const).rexp'
  apply hp.congr
  filter_upwards [hf.continuousAt.eventually (lt_mem_nhds h)] with x hx
  exact (Real.rpow_def_of_pos hx a).symm

end
end A002956.Power

namespace A002956.Power
open Filter Topology Asymptotics Finset Elementary
noncomputable section
variable {g : ℕ}

/-- Rationalization leaves positive radicands and nonzero denominators
at the expansion point. -/
theorem shape_analytic (hg : 0<g) (d s : ℕ) : AnalyticAt ℝ (shape g d s) 0 := by
  have hr : AnalyticAt ℝ (R g s) 0 := by unfold R; fun_prop
  have hp : 0 < R g s 0 := by norm_num [R]
  have hs : AnalyticAt ℝ (fun x => Real.sqrt (R g s x)) 0 := by
    simp only [Real.sqrt_eq_rpow]
    exact analytic_power hr hp _
  have hratio : AnalyticAt ℝ (fun x => 1/R g s x) 0 :=
    analyticAt_const.fun_div hr hp.ne'
  have hgap : AnalyticAt ℝ (gap g s) 0 := by
    unfold gap
    exact AnalyticAt.fun_div (by fun_prop) (hs.fun_add analyticAt_const) (by positivity)
  have harg : AnalyticAt ℝ (fun x => x / (H g * Real.sqrt (R g s x))) 0 := by
    have hh : 0<H g := by unfold H; positivity
    exact AnalyticAt.fun_div (by fun_prop) (analyticAt_const.fun_mul hs) (by positivity)
  unfold shape
  apply AnalyticAt.fun_mul
  · exact (analyticAt_const.fun_mul (analytic_power hratio (by positivity) _)).fun_mul hgap.rexp'
  · exact Finset.analyticAt_sum _ (fun i _ => analyticAt_const.fun_mul (harg.fun_pow i))

theorem taylor_zero (hg : 0<g) (d s : ℕ) :
    ∃ a : ℕ → ℝ, a 0 = shape g d s 0 ∧
      (fun q : ℕ => shape g d s (1 / Real.sqrt q) -
        ∑ i ∈ range (d+1), a i * (1 / Real.sqrt q)^i) =O[atTop]
      (fun q : ℕ => (1 / Real.sqrt q)^(d+1)) := by
  obtain ⟨a,ha,h⟩ := analytic_taylor (shape_analytic hg d s)
  exact ⟨a,ha,h d⟩

theorem taylor (hg : 0<g) (d s : ℕ) :
    ∃ a : ℕ → ℝ,
      (fun q : ℕ => shape g d s (1 / Real.sqrt q) -
        ∑ i ∈ range (d+1), a i * (1 / Real.sqrt q)^i) =O[atTop]
      (fun q : ℕ => (1 / Real.sqrt q)^(d+1)) := by
  obtain ⟨a,_,he⟩ := taylor_zero hg d s
  exact ⟨a,he⟩

end
end A002956.Power
