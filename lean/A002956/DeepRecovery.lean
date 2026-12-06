import A002956.Classification
import A002956.DeepCount
import A002956.DeepProfileOrder
import A002956.DeepNewton
import A002956.DeepDifference
import A002956.ProfileRowComplete
import A002956.DeepUnique
import A002956.DeepExpansion

namespace A002956
open Filter Topology Asymptotics Finset

/-- The finite identities and the analytic estimate are both internal. -/
theorem verified_rows (g : ℕ) (hg : g ∈ rows) : ProfileRow.Identity g := by
  obtain ⟨hl,hu⟩ := mem_Icc.mp hg
  by_cases h : 6 ≤ g
  · exact ProfileRow.upper_rows h hu
  have h5 : g ≤ 5 := by omega
  interval_cases g
  · exact ProfileRow.one
  · exact ProfileRow.two
  · exact ProfileRow.three
  · exact ProfileRow.four
  · exact ProfileRow.five

end A002956

namespace A002956.Deep
open Filter Asymptotics Finset
noncomputable section

theorem nine_kept {g : ℕ} (hg : g ∈ rows) : kept 9 g = range (maxDefect g+1) := by
  obtain ⟨gp,gu⟩ := mem_Icc.mp hg
  ext b
  rw [mem_kept,defect_cutoff gp,and_iff_right gu,mem_range,Nat.lt_succ_iff]

/-- Recenter the old offsets at q. Keeping the conversion through toNat
makes this work on every list, without auxiliary support checks. -/
private def recenter (t : List (ℤ × ℤ)) : List (ℤ × ℤ) :=
  t.map fun (s,c) => (((44+s).toNat:ℤ)-44,c)

private theorem recentered (t : List (ℤ × ℤ)) (f : ℕ → ℝ) {q : ℕ} (hq : 44 ≤ q) :
    DeepNewton.apply (recenter t) f q = Newton.applyShifts t f (q-44) := by
  simp only [DeepNewton.apply,recenter,List.map_map,Newton.applyShifts,Function.comp_def]
  congr 1
  apply List.map_congr_left
  rintro ⟨s,c⟩ _
  dsimp only
  rw [show ((q:ℤ)+(((44+s).toNat:ℤ)-44)).toNat = q-44+(44+s).toNat by omega]

private theorem old_expansion {g : ℕ} (hg : g ∈ rows) :
    (fun q => (∑ b ∈ kept 9 g, (ProfileRow.count g b q:ℝ)) -
      (g:ℝ) * ∑ j ∈ range (degree g+1), (((moments g)[j]?.getD 0 : ℚ):ℝ) *
        delta (partitionPart g) j q) =O[atTop] unitRate g (degree g+1) := by
  obtain ⟨gp,gu⟩ := mem_Icc.mp hg
  apply (stencil_rate gp (degree g+1) (recenter (Newton.remainders g))).congr' _
    Filter.EventuallyEq.rfl
  have h : ∀ᶠ q : ℕ in atTop, ∑ b ∈ range (maxDefect g+1), (ProfileRow.count g b q:ℝ) =
      Newton.applyShifts (shiftNumerators g) (partitionPart g) (q-44) := verified_rows g hg
  filter_upwards [h,eventually_ge_atTop (44:ℕ)] with q he hq
  rw [nine_kept hg,he,Newton.exact_row g gp gu,Newton.mainTerm,Nat.sub_add_cancel hq,
    recentered _ _ hq,add_sub_cancel_left]

private theorem new_expansion {g : ℕ} (hg : 0 < g) (b d : ℕ) :
    (fun q => (ProfileRow.count g b q:ℝ) -
      ∑ j ∈ range (d+1), (DeepNewton.coeff (DeepProfile.stencil g b) j:ℝ) *
        delta (partitionPart g) j q) =O[atTop] unitRate g (d+1) := by
  apply (stencil_rate hg (d+1) (DeepNewton.tail (DeepProfile.stencil g b) (d+1))).congr' _
    Filter.EventuallyEq.rfl
  filter_upwards [DeepProfile.eventually_stencil hg b,
    DeepNewton.exact_stencil (DeepProfile.stencil g b) d] with q he hq
  rw [he,hq,add_sub_cancel_left]

private def gap (g j : ℕ) : ℚ :=
  (∑ b ∈ kept 9 g, DeepNewton.coeff (DeepProfile.stencil g b) j) -
    (g:ℚ) * (moments g)[j]?.getD 0

private theorem gap_rate {g : ℕ} (hg : g ∈ rows) :
    (fun q => ∑ j ∈ range (degree g+1), (gap g j:ℝ) *
      delta (partitionPart g) j q) =O[atTop] unitRate g (degree g+1) := by
  have gp := (mem_Icc.mp hg).1
  have h := (old_expansion hg).sub (IsBigO.sum (s:=kept 9 g)
      (fun b _ => new_expansion gp b (degree g)))
  apply h.congr' _ Filter.EventuallyEq.rfl
  filter_upwards with q
  rw [sum_sub_distrib,sub_sub_sub_cancel_left,sum_comm,mul_sum,← sum_sub_distrib]
  apply sum_congr rfl
  intro j _
  rw [gap,Rat.cast_sub,Rat.cast_sum,Rat.cast_mul,Rat.cast_natCast,sub_mul,sum_mul,mul_assoc]

/-- At cutoff nine the coefficients obtained from the general construction
are exactly the previously verified rational moment table. -/
theorem nine_table {g j : ℕ} (hg : g ∈ rows) (hj : j ≤ degree g) :
    (∑ b ∈ kept 9 g, DeepNewton.coeff (DeepProfile.stencil g b) j) / (g:ℚ) =
      (moments g)[j]?.getD 0 := by
  have gp : 0 < g := (mem_Icc.mp hg).1
  have hz := unique gp (gap g) (gap_rate hg) hj
  rw [div_eq_iff (by positivity : (g:ℚ)≠0),mul_comm]
  exact sub_eq_zero.mp hz

end
end A002956.Deep

namespace A002956.Deep
open Filter Asymptotics Finset
noncomputable section

theorem coeff_nine {g j : ℕ} (hg : g ∈ rows) (hj : j ≤ degree g) :
    coeff g j = (moments g)[j]?.getD 0 := by
  obtain ⟨gp,gu⟩ := mem_Icc.mp hg
  rw [stable (L:=9) gp (by unfold degree at hj; omega),nine_table hg hj]

theorem row_nine (P : ℕ → ℕ → ℝ) {g : ℕ} (hg : g ∈ rows) :
    row 9 P g = formulaRow P g := by
  funext n
  simp only [row,weight,formulaRow,← show degree g = (9-g)/2 from rfl]
  split
  · congr 1
    exact sum_congr rfl fun j hj => by rw [coeff_nine hg (Nat.le_of_lt_succ (mem_range.mp hj))]
  · rfl

theorem recover_E : series 9 partitionPart = E := by
  funext n
  exact sum_congr rfl fun g hg => congrFun (row_nine partitionPart hg) n

theorem recover_F : series 9 (elementary 9) = F := by
  have hb : elementary 9 = elementaryPart := by
    funext g m
    rw [elementary,basis,Watson.series_formula,Polar.elementary_eq]
    rfl
  rw [hb]
  funext n
  exact sum_congr rfl fun g hg => congrFun (row_nine elementaryPart hg) n

theorem recover_scale : err 9 = remainderScale := by
  funext n
  norm_num [err,remainderScale,rate]

theorem recover_local : localSum 9 = total A002956.localRow := by
  funext n
  apply sum_congr rfl
  intro g hg
  rw [localRow,nine_kept hg]
  rfl

/-- All entries of the original estimate package follow from arbitrary depth. -/
theorem recover_estimates : Estimates := by
  constructor
  · rw [← recover_scale,← recover_local]
    exact localization 9 (by decide)
  · intro g hg
    have h : localRow 9 g = A002956.localRow g := by
      funext n
      rw [localRow,nine_kept hg]
      rfl
    rw [← recover_scale,← row_nine partitionPart hg,← h]
    exact row_rate hg
  · intro g hg s _
    have hb : elementaryPart g = basis g (degree g) := by
      funext q
      rw [basis,Watson.series_formula,Polar.elementary_eq]
      rfl
    rw [← recover_scale,hb]
    exact replace_at (mem_Icc.mp hg).1 (degree_precision (mem_Icc.mp hg).1 (mem_Icc.mp hg).2) 0 s

end
end A002956.Deep
