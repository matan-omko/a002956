import A002956.ProfileRowOne
import A002956.DeepUnique
import A002956.DeepCoefficients

namespace A002956.Deep
open Filter Asymptotics Finset LiftedParts KernelCount
open scoped Classical
noncomputable section
variable {g : ℕ}

private def attained (v : Counts g) :=
  univ.filter (fun t : Fin g => ∃ w ≤ v, A002956.weight w % g = t.val)

private theorem subset_mem {v w : Counts g} (hg : 0<g) (h : w≤v) :
    (⟨A002956.weight w % g,Nat.mod_lt _ hg⟩ : Fin g) ∈ attained v :=
  mem_filter.mpr ⟨mem_univ _,w,h,rfl⟩

theorem hist_zero (hg : 0<g) : hist g 0 = 0 := by
  haveI : IsEmpty {v : {v : Counts g // ZeroFree v} // reach v.val = 0} := by
    constructor
    intro v
    exact (card_pos.mpr (show (attained v.val.val).Nonempty from
      ⟨_,subset_mem hg le_rfl⟩)).ne' v.property
  simp [hist]

theorem hist_one (hg : 0<g) : hist g 1 = 1 := by
  have zero (w : Counts g) (hw : w≤0) : w=0 := le_antisymm hw (fun _ => Nat.zero_le _)
  have h0 : ZeroFree (0 : Counts g) := fun w hw _ => zero w hw
  have hr : reach (0 : Counts g) = 1 := by
    change (attained (0 : Counts g)).card = 1
    apply card_eq_one.mpr
    refine ⟨⟨0,hg⟩,?_⟩
    ext i
    rw [mem_singleton]
    constructor
    · intro h
      obtain ⟨w,hw,he⟩ := (mem_filter.mp h).2
      apply Fin.ext
      simpa [zero w hw,A002956.weight] using he.symm
    · rintro rfl
      exact mem_filter.mpr ⟨mem_univ _,0,le_rfl,by simp [A002956.weight]⟩
  let V := {v : {v : Counts g // ZeroFree v} // reach v.val = 1}
  have he (v : V) : v.val.val=0 := by
    have hcard : (attained v.val.val).card ≤ 1 := v.property.le
    have hm := card_le_one_iff.mp hcard (subset_mem hg le_rfl)
      (subset_mem hg (show (0 : Counts g)≤v.val.val from fun _ => Nat.zero_le _))
    apply v.val.property _ le_rfl
    rw [Nat.dvd_iff_mod_eq_zero]
    simpa [A002956.weight] using congrArg Fin.val hm
  exact Nat.card_eq_one_iff_unique.mpr
    ⟨⟨fun v w => Subtype.ext (Subtype.ext ((he v).trans (he w).symm))⟩,⟨⟨⟨0,h0⟩,hr⟩⟩⟩

theorem backward_eq_delta (f : ℕ → ℝ) (r m : ℕ) (h : r≤ m) :
    backward f r m = delta f r (m-r) := by
  induction r generalizing m with
  | zero => simp [backward,delta]
  | succ r ih =>
    rw [backward_step,ih m (by omega),ih (m-1) (by omega),delta,
      show m-(r+1)+1=m-r by omega,show m-1-r=m-(r+1) by omega]

theorem one_rate (hg : 0<g) :
    (fun q => (ProfileRow.count g 1 q:ℝ) - (g:ℝ)*delta (partitionPart g) 1 q)
      =O[atTop] unitRate g 2 := by
  let f (r q : ℕ) := (hist g r:ℝ)*((g:ℝ)*backward (partitionPart g) r (q+1))
  have hh (r : ℕ) (hr : r∈(range (g+1)).erase 1) : f r =O[atTop] unitRate g 2 := by
    by_cases hz : r=0
    · rw [show f r=0 by funext q; simp [f,hz,hist_zero hg]]
      exact isBigO_zero _ _
    have h2 : 2≤r := by have := (mem_erase.mp hr).1; omega
    have h := (local_diff hg r ((1:ℤ)-r)).trans (unit_mono g h2)
    apply ((h.const_mul_left (g:ℝ)).const_mul_left (hist g r:ℝ)).congr' _
      Filter.EventuallyEq.rfl
    filter_upwards [eventually_ge_atTop r] with q hq
    dsimp only [f]
    rw [backward_eq_delta _ _ _ (by omega),
      show ((q:ℤ)+(1-r)).toNat=q+1-r by omega]
  apply (IsBigO.sum hh).congr' _ Filter.EventuallyEq.rfl
  filter_upwards [eventually_gt_atTop (g+2)] with q hq
  have h : (ProfileRow.count g 1 q:ℝ) = ∑ r ∈ range (g+1),f r q :=
    ProfileRow.one_count hg (by omega) (by omega)
  rw [h,← sum_erase_add _ _ (show 1 ∈ range (g+1) from mem_range.mpr (by omega)),
    show f 1 q=(g:ℝ)*delta (partitionPart g) 1 q by
      dsimp only [f]
      rw [hist_one hg,backward_eq_delta _ _ _ (by omega)]
      simp,add_sub_cancel_right]

end
end A002956.Deep

namespace A002956.Deep
open Filter Asymptotics Finset DeepProfile
noncomputable section
variable {g : ℕ}

theorem integer_newton (t : List (ℤ × ℤ)) (j : ℕ) :
    ∃ z : ℤ, DeepNewton.coeff t j = (z:ℚ) := by
  have h (l : List (ℤ × ℤ)) : ∃ z : ℤ, DeepNewton.coeff l 0 = (z:ℚ) := by
    induction l with
    | nil => exact ⟨0,by simp [DeepNewton.coeff]⟩
    | cons p l ih =>
      obtain ⟨s,c⟩ := p
      obtain ⟨z,hz⟩ := ih
      exact ⟨c+z,by rw [DeepNewton.coeff_cons,hz]; simp [newtonCoeff]⟩
  simpa only [DeepNewton.coeff_tail,zero_add] using h (DeepNewton.tail t j)

/-- Multiplying any universal coefficient by its colour count clears
all denominators, at every order. -/
theorem denominator (g j : ℕ) : ∃ z : ℤ, coeff g j = (z:ℚ) / g := by
  choose z hz using fun b => integer_newton (stencil g b) j
  refine ⟨∑ b ∈ kept (g+2*j) g, z b,?_⟩
  simp only [coeff,hz,Int.cast_sum]

theorem den_dvd (g j : ℕ) : (coeff g j).den ∣ g := by
  obtain ⟨z,hz⟩ := denominator g j
  rw [hz]
  exact Int.natCast_dvd_natCast.mp (by
    simpa only [Rat.divInt_eq_div,Int.cast_natCast] using Rat.den_dvd z (g:ℤ))

theorem identify_first (hg : 0<g) {b : ℕ} (u v : ℚ)
    (h : (fun q => (ProfileRow.count g b q:ℝ) -
      ((u:ℝ)*partitionPart g q+(v:ℝ)*delta (partitionPart g) 1 q)) =O[atTop] unitRate g 2) :
    DeepNewton.coeff (stencil g b) 0 = u ∧ DeepNewton.coeff (stencil g b) 1 = v := by
  let w (i : ℕ) := DeepNewton.coeff (stencil g b) i - (if i=0 then u else v)
  have hw : (fun q => ∑ i ∈ range (1+1), (w i:ℝ)*delta (partitionPart g) i q)
      =O[atTop] unitRate g (1+1) := by
    apply (h.sub (newton_rate hg b 1)).congr' _ Filter.EventuallyEq.rfl
    filter_upwards [eventually_stencil hg b] with q hq
    rw [hq]
    simp only [sum_range_succ,sum_range_zero,w,Rat.cast_sub,if_true,
      if_neg (by decide : (1:ℕ)≠0),delta]
    ring
  have hh (j : ℕ) (hj : j≤1) := sub_eq_zero.mp (unique hg w hw hj)
  exact ⟨by simpa using hh 0 (by decide),by simpa using hh 1 le_rfl⟩

theorem stencil_zero (hg : 0<g) :
    DeepNewton.coeff (stencil g 0) 0 = Nat.card {v : Counts g // ZeroFree v} ∧
    DeepNewton.coeff (stencil g 0) 1 = 0 := by
  apply identify_first hg
  apply (isBigO_zero _ _).congr' _ Filter.EventuallyEq.rfl
  filter_upwards [eventually_gt_atTop (0:ℕ)] with q hq
  simp [ProfileRow.zero_count hg hq,partitionPart]

theorem stencil_one (hg : 0<g) :
    DeepNewton.coeff (stencil g 1) 1 = (g:ℚ) := by
  apply (identify_first hg (b:=1) 0 g ?_).2
  simpa using one_rate hg

/-- The defect-zero term counts zero-sum-free kernel vectors. -/
theorem constant_coeff (hg : 0<g) :
    coeff g 0 = (Nat.card {v : Counts g // ZeroFree v}:ℚ) / g := by
  have h : kept (g+2*0) g = {0} := by
    ext b
    rw [mem_kept,mem_singleton,quarterCost]
    split <;> omega
  rw [coeff,h,sum_singleton,(stencil_zero hg).1]

/-- The leading difference from defect one is contributed exactly once,
by the empty kernel. -/
theorem linear_coeff (hg : 0<g) : coeff g 1 = 1 := by
  have h : kept (g+2*1) g = {0,1} := by
    ext b
    rw [mem_kept,mem_insert,mem_singleton,quarterCost]
    split <;> omega
  rw [coeff,h,sum_insert (by simp),sum_singleton,(stencil_zero hg).2,
    stencil_one hg,zero_add,div_self (by positivity)]

end
end A002956.Deep
