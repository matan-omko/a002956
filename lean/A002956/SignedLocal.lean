import A002956.SignedDifference

namespace A002956.Power
open Filter Topology Asymptotics Finset Deep.Unsum Elementary
noncomputable section

def signedSource (b : Bool) (K : ℕ) : ℕ → ℕ → ℝ :=
  if b then Deep.elementary (K+1) else partitionPart

theorem signedApprox_eq (b : Bool) (K : ℕ) :
    signedApprox b K = Deep.series (K+1) (signedSource b K) := by cases b <;> rfl

theorem delta_sub (u v : ℕ → ℝ) (i q : ℕ) :
    delta (fun m => u m - v m) i q = delta u i q - delta v i q := by
  induction i generalizing q with
  | zero => rfl
  | succ i ih => simp only [delta,ih]; ring

/-- The exact new difference and all contributions from replacing the
old row by the truncated elementary formula. -/
theorem local_signed_step (b : Bool) {g j K : ℕ} (_hg : 0<g) (h : g+2*(j+1)=K+2) (q : ℕ) :
    localValue g (j+1) q - frozen (signedSource b K) (K+1) g q =
      prefactor g q * ((Deep.coeff g (j+1):ℝ)*delta (partitionPart g) (j+1) q +
        ∑ i ∈ range (j+1), (Deep.coeff g i:ℝ) *
          delta (fun m => partitionPart g m - (if b then Deep.basis g j m else partitionPart g m)) i q) := by
  have hj : (K+1-g)/2 = j := by omega
  have hs : signedSource b K g = (fun m => if b then Deep.basis g j m else partitionPart g m) := by
    cases b <;> simp [signedSource,Deep.elementary,hj]
  rw [localValue,frozen,hj,hs,← mul_sub,sum_range_succ _ (j+1)]
  simp only [delta_sub,mul_sub,sum_sub_distrib,prefactor]
  ring

private def topShape (g d s : ℕ) (v : ℝ) :=
  lead g * (1/R g s v)^B g * Real.exp (gap g s v) *
    (Watson.coefficient g d / (H g * Real.sqrt (R g s v))^d)

private theorem topShape_limit {g : ℕ} (hg : 0<g) (d s : ℕ) :
    Tendsto (fun q : ℕ => topShape g d s (1/Real.sqrt q)) atTop
      (𝓝 (Leading.amplitude g * (Watson.coefficient g d / (speed g)^d))) := by
  have he : H g * Real.sqrt 24 = speed g := by unfold H speed c; ring
  have h0 : topShape g d s 0 =
      Leading.amplitude g * (Watson.coefficient g d / (speed g)^d) := by
    simp [topShape,Leading.amplitude,R,gap,he]
  rw [← h0]
  have hp : 0 < R g s 0 := by norm_num [R]
  have hr : ContinuousAt (R g s) 0 := by unfold R; fun_prop
  have hH : 0 < H g := by unfold H; positivity
  have h : ContinuousAt (topShape g d s) 0 := by
    unfold topShape gap
    fun_prop (disch := first | positivity | left; positivity)
  exact h.tendsto.comp parameter_limit

theorem signed_watson {g : ℕ} (hg : 0<g) (j s : ℕ) :
    Tendsto (fun q : ℕ => prefactor g q * (partitionPart g (q+s) - Deep.basis g j (q+s)) /
      (1/Real.sqrt q)^(j+1)) atTop
      (𝓝 (Leading.amplitude g * (Watson.coefficient g (j+1) / (speed g)^(j+1)))) := by
  have hfit : Fit (fun q => prefactor g q * (partitionPart g (q+s) - Deep.basis g (j+1) (q+s)))
      0 (j+1) := by
    simpa [Fit] using normalize_rate hg (Deep.replace_shift (d:=j+1) hg s)
  have ha := hfit.extract.add (topShape_limit hg (j+1) s)
  simp only [Pi.zero_apply,zero_mul,sum_const_zero,sub_zero,zero_add] at ha
  apply ha.congr'
  filter_upwards [shape_eq hg j s,shape_eq hg (j+1) s,eventually_gt_atTop (0:ℕ)] with q h0 h1 hq
  rw [mul_sub,mul_sub,prefactor,h0,h1,shape,shape,topShape,sum_range_succ _ (j+1),div_pow]
  have hq' : 0 < 1/Real.sqrt q := by positivity
  generalize (1/Real.sqrt q) = v at *
  field_simp only [hq'.ne']
  ring

private theorem error_diff (b : Bool) {g : ℕ} (hg : 0<g) (j i s : ℕ) :
    Tendsto (fun q : ℕ => prefactor g q *
      delta (fun m => partitionPart g m - (if b then Deep.basis g j m else partitionPart g m)) i (q+s) /
        (1/Real.sqrt q)^(j+1)) atTop
      (𝓝 (if i = 0 then (if b then Leading.amplitude g *
        (Watson.coefficient g (j+1)/(speed g)^(j+1)) else 0) else 0)) := by
  induction i generalizing s with
  | zero =>
    cases b
    · simp [delta]
    · simpa [delta] using signed_watson hg j s
  | succ i ih =>
    simpa only [delta,Nat.add_assoc,mul_sub,sub_div,sub_self,if_neg (Nat.succ_ne_zero i)] using
      (ih (s+1)).sub (ih s)

def signedLocalTerm (b : Bool) (g d : ℕ) :=
  (Deep.coeff g d:ℝ) * (Leading.amplitude g * (speed g/2)^d) +
  (Deep.coeff g 0:ℝ) * (if b = true ∧ 0 < d then
    Leading.amplitude g * (Watson.coefficient g d / (speed g)^d) else 0)

theorem local_signed_limit (b : Bool) {g j K : ℕ} (hg : 0<g) (h : g+2*(j+1)=K+2) :
    Tendsto (fun q : ℕ => (localValue g (j+1) q - frozen (signedSource b K) (K+1) g q) /
      (1/Real.sqrt q)^(j+1)) atTop (𝓝 (signedLocalTerm b g (j+1))) := by
  have hs := tendsto_finset_sum (range (j+1)) fun i _ =>
    (error_diff b hg j i 0).const_mul (Deep.coeff g i:ℝ)
  simp only [Nat.add_zero,mul_ite,mul_zero,sum_ite_eq',mem_range,Nat.zero_lt_succ,if_true] at hs
  have ht := ((signed_difference hg (j+1)).const_mul (Deep.coeff g (j+1):ℝ)).add hs
  simp only [signedLocalTerm,and_true,Nat.zero_lt_succ,mul_ite,mul_zero]
  apply ht.congr'
  filter_upwards [eventually_gt_atTop (0:ℕ)] with q hq
  rw [local_signed_step b hg h q,← prefactor_div hq,mul_add,add_div,mul_sum,sum_div]
  congr 1
  · ring
  · apply sum_congr rfl
    intro i _
    ring

end
end A002956.Power
