import A002956.CoeffNext

/-!
# Large colour counts reduce to the kernel histogram

For g > 2(j−1) only defect one can contribute to order j > 0.
Read its entire Newton expansion from the number of distinct subset sums.
-/

namespace A002956.Deep
open Finset Filter Asymptotics DeepProfile LiftedParts KernelCount
noncomputable section
variable {g : ℕ}

private def back : ℕ → ℤ → ℤ → List (ℤ × ℤ)
  | 0, s, a => [(s,a)]
  | r+1, s, a => back r s a ++ back r (s-1) (-a)

private theorem back_apply (r : ℕ) (s a : ℤ) (f : ℕ → ℝ) (q : ℕ) :
    DeepNewton.apply (back r s a) f q = a * backward f r ((q:ℤ)+s).toNat := by
  induction r generalizing s a with
  | zero => simp [back,DeepNewton.apply,backward]
  | succ r ih =>
    rw [back,DeepNewton.apply_append,ih,ih,backward_step,Int.cast_neg,
      show ((q:ℤ)+(s-1)).toNat=((q:ℤ)+s).toNat-1 by omega]
    ring

private theorem back_coeff (r : ℕ) (s a : ℤ) (j : ℕ) :
    DeepNewton.coeff (back r s a) j =
      if r ≤ j then a * newtonCoeff (s-r) (j-r) else 0 := by
  induction r generalizing s a j with
  | zero => simp [back,DeepNewton.coeff]
  | succ r ih =>
    rw [back,DeepNewton.coeff_append,ih,ih,Int.cast_neg]
    by_cases h : r ≤ j
    · rw [if_pos h,if_pos h]
      by_cases he : r = j
      · subst j
        simp [newtonCoeff]
      · have hj : r+1 ≤ j := by omega
        rw [if_pos hj,show j-r=j-(r+1)+1 by omega,
          show s-(r:ℤ)=s-1-r+1 by omega,DeepNewton.pascal,
          show s-↑(r+1:ℕ)=s-1-r by omega]
        ring
    · simp [h,show ¬ r+1≤j by omega]

private theorem arbitrary_rate (hg : 0<g) (t : List (ℤ × ℤ)) (j : ℕ) :
    (fun q => DeepNewton.apply t (partitionPart g) q -
      ∑ i ∈ range (j+1), (DeepNewton.coeff t i:ℝ)*delta (partitionPart g) i q)
      =O[atTop] unitRate g (j+1) := by
  apply (stencil_rate hg (j+1) (DeepNewton.tail t (j+1))).congr' _ Filter.EventuallyEq.rfl
  filter_upwards [DeepNewton.exact_stencil t j] with q h
  rw [h,add_sub_cancel_left]

private theorem identify_sum (hg : 0<g) (b j : ℕ) (s : Finset ℕ)
    (t : ℕ → List (ℤ × ℤ)) (he : ∀ᶠ q in atTop,
      (ProfileRow.count g b q:ℝ) = ∑ r ∈ s, DeepNewton.apply (t r) (partitionPart g) q) :
    DeepNewton.coeff (stencil g b) j = ∑ r ∈ s, DeepNewton.coeff (t r) j := by
  let u (i : ℕ) := DeepNewton.coeff (stencil g b) i - ∑ r ∈ s, DeepNewton.coeff (t r) i
  have h : (fun q => ∑ i ∈ range (j+1), (u i:ℝ)*delta (partitionPart g) i q)
      =O[atTop] unitRate g (j+1) := by
    apply ((IsBigO.sum (s:=s) (fun r _ => arbitrary_rate hg (t r) j)).sub
      (newton_rate hg b j)).congr' _ Filter.EventuallyEq.rfl
    filter_upwards [eventually_stencil hg b,he] with q hq ha
    rw [hq] at ha
    simp only [Pi.sub_apply,u,Rat.cast_sub,Rat.cast_sum,sub_mul,sum_mul,sum_sub_distrib,ha]
    rw [sum_comm (s:=s)]
    ring
  exact sub_eq_zero.mp (unique hg u h (le_refl j))

theorem zero_defect_high (hg : 0<g) {j : ℕ} (hj : 0<j) :
    DeepNewton.coeff (stencil g 0) j = 0 := by
  let a : ℤ := Nat.card {v : Counts g // ZeroFree v}
  rw [identify_sum hg 0 j {0} (fun _ => back 0 0 a) ?_,sum_singleton,back_coeff]
  · obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
    simp [DeepNewton.zero_coeff]
  filter_upwards [eventually_gt_atTop (0:ℕ)] with q hq
  simp [ProfileRow.zero_count hg hq,back_apply,a,backward,partitionPart]

/-- All orders of the one-defect expansion, including the factor g. -/
theorem one_defect_hist (hg : 0<g) (j : ℕ) :
    DeepNewton.coeff (stencil g 1) j = (g:ℚ) *
      ∑ r ∈ range (j+1), (hist g r:ℚ)*newtonCoeff (1-r) (j-r) := by
  let t (r : ℕ) := back r 1 ((g:ℤ)*(hist g r:ℤ))
  have he : ∀ᶠ q in atTop, (ProfileRow.count g 1 q:ℝ) =
      ∑ r ∈ range (g+1), DeepNewton.apply (t r) (partitionPart g) q := by
    filter_upwards [eventually_gt_atTop (g+2)] with q hq
    rw [ProfileRow.one_count hg (by omega) (by omega)]
    apply sum_congr rfl
    intro r _
    simp only [t,back_apply,Int.cast_mul,Int.cast_natCast,show ((q:ℤ)+1).toNat=q+1 by omega]
    ring
  rw [identify_sum hg 1 j _ t he,mul_sum]
  let f := fun r : ℕ => (g:ℚ)*((hist g r:ℚ)*newtonCoeff (1-r) (j-r))
  have ht (r : ℕ) : DeepNewton.coeff (t r) j = if r≤j then f r else 0 := by
    simp [t,back_coeff,f,mul_assoc]
  simp_rw [ht]
  rw [← sum_filter]
  apply sum_subset
  · intro r hr
    exact mem_range.mpr (Nat.lt_succ_of_le (mem_filter.mp hr).2)
  intro r hr hn
  have hg' : g < r := by
    simp only [mem_filter,mem_range,not_and] at hn
    have := mem_range.mp hr
    omega
  simp [f,hist_outside hg']

/-- Large colour counts require no positive-profile state computation. -/
theorem coeff_hist {j : ℕ} (hj : 0<j) (h : 2*(j-1)<g) :
    coeff g j = ∑ r ∈ range (j+1), (hist g r:ℚ)*newtonCoeff (1-r) (j-r) := by
  have hg : 0<g := by omega
  rw [coeff_short hg hj,Nat.div_eq_of_lt h,zero_add,sum_range_succ,sum_range_succ,sum_range_zero,
    zero_defect_high hg hj,zero_add,zero_add,one_defect_hist hg]
  exact mul_div_cancel_left₀ _ (by positivity)

end
end A002956.Deep
