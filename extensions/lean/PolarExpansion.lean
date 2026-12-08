import PolarDeform

namespace A002956.Circle
open Complex Finset MeasureTheory
noncomputable section
variable {g m L j : ℕ} {t x : ℝ}

def polarRoot (g j : ℕ) := Real.sqrt (1-24*(j:ℝ)/g)

def polarArcs (g L : ℕ) (x : ℝ) :=
  ∑ j ∈ range L, (partitions g j:ℝ) * (polarRoot g j ^ (Polar.orderI g) * arc g (polarRoot g j*x))

theorem polar_root_bounds (hj : 24*j < g) : 0 < polarRoot g j ∧ polarRoot g j ≤ 1 ∧
    polarRoot g j ^ 2 = 1 - 24*(j:ℝ)/g := by
  have hg : 0 < (g:ℝ) := by exact_mod_cast (show 0 < g by omega)
  have hp : 0 < 1-24*(j:ℝ)/g := sub_pos.mpr ((div_lt_one hg).mpr (by exact_mod_cast hj))
  unfold polarRoot
  exact ⟨Real.sqrt_pos.mpr hp, Real.sqrt_le_iff.mpr
    ⟨by norm_num,by rw [one_pow]; exact sub_le_self _ (by positivity)⟩, Real.sq_sqrt hp.le⟩

private theorem polar_phase (h : Saddle g m t x) (hj : 24*j < g) (θ : ℝ) :
    -(j:ℂ)*(4*Real.pi^2/((t:ℂ)+θ*I)) =
      -((x:ℂ)/2*(1-(polarRoot g j:ℂ)^2))*(1+(θ/t:ℝ)*I)⁻¹ := by
  have ht : (t:ℂ) ≠ 0 := ofReal_ne_zero.mpr h.tp.ne'
  have hg : (g:ℂ) ≠ 0 := by exact_mod_cast h.gp.ne'
  have hw : (1+(θ/t:ℝ)*I:ℂ) ≠ 0 := slitPlane_ne_zero (by simp [mem_slitPlane_iff])
  have he : (t:ℂ)+θ*I=(t:ℂ)*(1+(θ/t:ℝ)*I) := by push_cast; field_simp
  have hr : (polarRoot g j:ℂ)^2 = 1-24*(j:ℂ)/g := by
    have e := congrArg Complex.ofReal (polar_root_bounds hj).2.2
    push_cast at e
    exact e
  have hc : (t:ℂ)*x=(Real.pi:ℂ)^2*g/3 := by
    have e := h.tx
    unfold c at e
    exact_mod_cast e
  rw [hr,sub_sub_cancel,he]
  rw [div_eq_mul_inv,mul_inv_rev]
  have heq : -(j:ℂ)*(4*Real.pi^2)*(t:ℂ)⁻¹ = -((x:ℂ)/2*(24*(j:ℂ)/g)) := by
    field_simp
    linear_combination -24 * (j:ℂ) * hc
  rw [← heq]
  ring

private theorem polar_model_sum (h : Saddle g m t x) (hL : ∀ j < L, 24*j < g) (θ : ℝ) :
    (polarModel g L t x θ).re = amp g t *
      ∑ j ∈ range L, (partitions g j:ℝ) * (dual g x (polarRoot g j) (1+(θ/t:ℝ)*I)).re := by
  rw [polarModel,polarCut,Finset.mul_sum,Complex.re_sum,Finset.mul_sum]
  refine sum_congr rfl fun j hj => ?_
  rw [polar_phase h (hL j (mem_range.mp hj)),dual]
  have he (a b : ℂ) : (amp g t:ℂ)*a*((partitions g j:ℂ)*b) =
      (amp g t:ℂ)*((partitions g j:ℂ)*(a*b)) := by ring
  rw [he]
  simp [mul_re]

theorem integral_polar_sum (h : Saddle g m t x) (hL : ∀ j < L, 24*j < g) :
    (∫ θ in (0:ℝ)..t, (polarModel g L t x θ).re) = amp g t*t *
      ∑ j ∈ range L, (partitions g j:ℝ) * segment g x (polarRoot g j) 1 := by
  let F (j : ℕ) (y : ℝ) := (partitions g j:ℝ) * (dual g x (polarRoot g j) (1+y*I)).re
  let H (y : ℝ) := ∑ j ∈ range L, F j y
  have hF (j : ℕ) : Continuous (F j) := by
    simpa only [F,Complex.ofReal_one] using (continuous_const (y:=(partitions g j:ℝ))).mul
      (dual_cont g x (polarRoot g j) (r:=1) zero_lt_one)
  have he : (∫ θ in (0:ℝ)..t, amp g t * H (θ/t)) =
      amp g t*t*(∫ y in (0:ℝ)..1, H y) := by
    rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_comp_div H h.tp.ne',
      zero_div,div_self h.tp.ne',smul_eq_mul,mul_assoc]
  have hi : (∫ y in (0:ℝ)..1, H y) =
      ∑ j ∈ range L, (partitions g j:ℝ) * segment g x (polarRoot g j) 1 := by
    unfold H
    rw [intervalIntegral.integral_finset_sum (f:=F)
      (fun j _ => (hF j).intervalIntegrable 0 1)]
    refine sum_congr rfl fun j hj => ?_
    simp only [F,intervalIntegral.integral_const_mul,segment,Complex.ofReal_one]
  rw [← hi,← he]
  simp_rw [polar_model_sum h hL]
  rfl

theorem polar_mass (g L : ℕ) :
    ∑ j ∈ range L, (partitions g j:ℝ) ≤ 2*3^g*Real.exp L := by
  have h : ‖polarCut g L 1‖ ≤ 2*3^g := by
    have hh := polar_tail g L (z:=1) (by simp)
    simp at hh
    have h1 := norm_sub_le (P (1:ℂ)^g) (P (1:ℂ)^g - polarCut g L 1)
    rw [sub_sub_cancel,norm_pow] at h1
    linarith [pow_le_pow_left₀ (norm_nonneg _) (P_bound_three (z:=1) (by simp)) g]
  have hr : ∑ j ∈ range L, (partitions g j:ℝ)*Real.exp (-(j:ℝ)) ≤ 2*3^g := by
    apply le_trans _ ((Complex.re_le_norm _).trans h)
    simp [polarCut,Complex.re_sum,mul_re,Complex.exp_re]
  apply le_trans _ (mul_le_mul_of_nonneg_right hr (Real.exp_pos _).le)
  rw [Finset.sum_mul]
  refine sum_le_sum fun j hj => ?_
  rw [mul_assoc,← Real.exp_add]
  exact le_mul_of_one_le_right (by positivity) (Real.one_le_exp_iff.mpr
    (by have h' : (j:ℝ) < L := by exact_mod_cast mem_range.mp hj
        linarith))

theorem polar_arc_transfer (hx : 0 ≤ x) (hL : ∀ j < L, 24*j < g) :
    |(∑ j ∈ range L, (partitions g j:ℝ) * segment g x (polarRoot g j) 1) -
      polarArcs g L x| ≤ 6 * 6^g * Real.exp (L + 3*x/4) := by
  rw [polarArcs,← Finset.sum_sub_distrib]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply le_trans _ ((mul_le_mul_of_nonneg_right (polar_mass g L)
    (by positivity : 0 ≤ 3 * ((2:ℝ)^g * Real.exp (3*x/4)))).trans_eq
      (by rw [Real.exp_add,show (6:ℝ) = 2*3 by norm_num,mul_pow]; ring))
  rw [Finset.sum_mul]
  refine sum_le_sum fun j hj => ?_
  obtain ⟨hu,hu',_⟩ := polar_root_bounds (hL j (mem_range.mp hj))
  rw [← mul_sub,abs_mul,abs_of_nonneg (Nat.cast_nonneg _)]
  exact mul_le_mul_of_nonneg_left (dual_arc_bound g hx hu hu') (by positivity)

/-- Approximation by any initial segment of strictly polar cosine arcs,
with constants uniform in both the number of colours and the depth. -/
theorem uniform_arcs (h : Saddle g m t x) (hL : ∀ j < L, 24*j < g) :
    |Real.pi*partitionPart g m - amp g t*t*polarArcs g L x| ≤
      (Real.pi+6) * amp g t * 6^g * Real.exp (L+x-polarRate g L*x) := by
  have ht := h.tp
  have ha : 0 ≤ amp g t := by unfold amp; positivity
  have he := uniform_polar h L
  rw [integral_polar_sum h hL] at he
  have hr : polarRate g L ≤ 1/4 := by
    apply (min_le_left _ _).trans
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith [Real.two_le_pi]
  have hp : Real.exp (L+3*x/4) ≤ Real.exp (L+x-polarRate g L*x) :=
    Real.exp_monotone (by linarith [mul_le_mul_of_nonneg_right hr h.xp.le])
  have hm := (polar_arc_transfer h.xp.le hL).trans
    (mul_le_mul_of_nonneg_left hp (by positivity))
  have hb := mul_le_mul (mul_le_of_le_one_right ha (show t ≤ 1 by linarith [h.small]))
    hm (abs_nonneg _) ha
  rw [← abs_of_nonneg (show 0 ≤ amp g t*t by positivity),← abs_mul,mul_sub] at hb
  exact ((abs_sub_le _ _ _).trans (add_le_add he hb)).trans_eq (by ring)

/-- The number of strictly positive dual saddles, including j=0. -/
def polarDepth (g : ℕ) := (g+23)/24

theorem polarDepth_iff (g j : ℕ) : j < polarDepth g ↔ 24*j < g := by
  unfold polarDepth
  omega

theorem polarRate_full (hg : 0 < g) : polarRate g (polarDepth g) = 1/(35*Real.pi^2) := by
  have he : (g:ℝ) ≤ 24*(polarDepth g:ℝ) := by
    exact_mod_cast (show g ≤ 24*polarDepth g by unfold polarDepth; omega)
  have hp : 0 < (g:ℝ) := by exact_mod_cast hg
  apply min_eq_left
  apply le_trans (b:=(1:ℝ)/2)
  · rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith [Real.two_le_pi]
  · rw [div_le_div_iff₀ (by norm_num) hp]
    linarith

open Elementary in
/-- Full finite cosine-arc replacement for the partition kernel.
All quantities are explicit and the saving in X is independent of g. -/
theorem all_polar_arcs (hg : 0 < g) (hm : g ≤ m) (hx : 2*c g ≤ X g m) :
    let x := X g m
    let t := c g / x
    |Real.pi * partitionPart g m - amp g t*t*polarArcs g (polarDepth g) x| ≤
      (Real.pi+6) * amp g t * 6^g * Real.exp (polarDepth g+x-x/(35*Real.pi^2)) := by
  obtain ⟨t,h⟩ := finite_saddle hg hm hx
  have e := uniform_arcs h (L:=polarDepth g) (fun j hj => (polarDepth_iff g j).mp hj)
  have ht : c g / X g m = t := by rw [← h.tx,mul_div_cancel_right₀ _ h.xp.ne']
  rw [polarRate_full hg,one_div,inv_mul_eq_div] at e
  dsimp only
  rw [ht]
  exact e

end
end A002956.Circle
