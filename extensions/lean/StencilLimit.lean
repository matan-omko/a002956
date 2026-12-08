import WindowEval
import A002956.PowerLocal
import A002956.CoeffNext

namespace A002956.Correction
open Filter Asymptotics Finset Deep DeepProfile LiftedParts
noncomputable section
variable {g m j : ℕ}

/-- A single finite set of defects suffices through degree ⌊(m-g)/2⌋.
Every omitted term is annihilated by the all-colour obstruction. -/
theorem stencil_coeff (hg : 0<g) (hj : g+2*j ≤ m) :
    coeff g j = (∑ b ∈ insert 0 (defects m g),
      DeepNewton.coeff (stencil g b) j) / (g:ℚ) := by
  rw [stable hg hj]
  congr 1
  symm
  apply sum_subset
  · intro b hb
    rw [mem_kept,quarterCost]
    rcases mem_insert.mp hb with rfl|hb
    · simp only [if_true]
      omega
    obtain ⟨hx,hy⟩ := mem_filter.mp hb
    have hp := (mem_Icc.mp hx).1
    rw [if_neg (by omega)]
    have := Nat.le_mul_of_pos_left (b-1) hg
    omega
  intro b hb hout
  have hp : 0<b := by
    by_contra! hn
    exact hout (mem_insert.mpr (.inl (by omega)))
  apply colour_vanish hg hp
  have hbm := (keep_bounds (mem_kept.mp hb)).2
  by_contra! h
  unfold colourDepth at h
  exact hout (mem_insert.mpr (.inr (mem_filter.mpr ⟨mem_Icc.mpr ⟨hp,hbm.le⟩,by omega⟩)))

theorem signed_stencil (hg : 0<g) (hgm : g ≤ m) :
    ∀ᶠ q : ℕ in atTop,
      (Nat.card {v : Counts g // ZeroFree v} : ℝ) * partitionPart g q +
        ∑ b ∈ defects m g, signedDefect partitionPart (g*q) g b =
      ∑ b ∈ insert 0 (defects m g), DeepNewton.apply (stencil g b) (partitionPart g) q := by
  have hall : ∀ᶠ q : ℕ in atTop, ∀ b ∈ defects m g,
      (ProfileRow.count g b q : ℝ) = DeepNewton.apply (stencil g b) (partitionPart g) q :=
    (eventually_all_finset _).mpr fun b _ => eventually_stencil hg b
  filter_upwards [hall,eventually_stencil hg 0,eventually_gt_atTop (2*m),
    eventually_ge_atTop (m^2)] with q ha hz hq hq'
  have hzero : 0 ∉ defects m g := by simp [defects]
  have hp : 0<q := by omega
  have hrow : g ∈ rows m (g*q) := mem_filter.mpr
    ⟨Nat.mem_divisors.mpr ⟨dvd_mul_right _ _,(Nat.mul_pos hg hp).ne'⟩,hgm⟩
  have hn : m^2≤g*q := hq'.trans (Nat.le_mul_of_pos_left _ hg)
  rw [sum_insert hzero,← hz,ProfileRow.zero_count hg hp,Nat.cast_mul]
  apply congrArg ((Nat.card {v : Counts g // ZeroFree v} : ℝ) * partitionPart g q + ·)
  apply sum_congr rfl
  intro b hb
  have hl := (mem_Icc.mp (mem_filter.mp hb).1).2
  rw [signed_eval _ hn hrow hb,Nat.mul_div_cancel_left _ hg,← ha b hb,
    ProfileRow.defect_count hg (by omega)]

/-- Identification of the fixed-row expansion of the signed cap formula.
The normalization includes the kernel factor 1/g exactly once. -/
theorem stencil_limit (hg : 0<g) (hgm : g ≤ m) :
    (fun q => Power.prefactor g q *
      ((Nat.card {v : Counts g // ZeroFree v} : ℝ) * partitionPart g q +
        ∑ b ∈ defects m g, signedDefect partitionPart (g*q) g b) / g -
      Power.localValue g ((m-g)/2) q) =O[atTop]
        (fun q : ℕ => (1/Real.sqrt q)^((m-g)/2+1)) := by
  let d := (m-g)/2
  have h := IsBigO.sum (s:=insert 0 (defects m g)) (fun b _ => newton_rate hg b d)
  have hn := Power.normalize_rate hg (h.const_mul_left (g:ℝ)⁻¹)
  apply hn.congr' _ Filter.EventuallyEq.rfl
  filter_upwards [signed_stencil hg hgm] with q he
  change Power.prefactor g q * ((g:ℝ)⁻¹ * ∑ b ∈ insert 0 (defects m g),
      (DeepNewton.apply (stencil g b) (partitionPart g) q -
        ∑ i ∈ range (d+1), (DeepNewton.coeff (stencil g b) i:ℝ)*delta (partitionPart g) i q)) =
    _ - Power.localValue g d q
  have hsum : ∑ i ∈ range (d+1), (coeff g i:ℝ)*delta (partitionPart g) i q =
      (∑ b ∈ insert 0 (defects m g),
        ∑ i ∈ range (d+1), (DeepNewton.coeff (stencil g b) i:ℝ)*delta (partitionPart g) i q) / g := by
    rw [sum_comm,sum_div]
    apply sum_congr rfl
    intro i hi
    have hil := mem_range.mp hi
    rw [stencil_coeff hg (show g+2*i ≤ m by unfold d at hil; omega),
      Rat.cast_div,Rat.cast_sum,Rat.cast_natCast,← sum_mul,div_mul_eq_mul_div]
  rw [sum_sub_distrib,he,Power.localValue,hsum]
  unfold Power.prefactor
  ring

end
end A002956.Correction
