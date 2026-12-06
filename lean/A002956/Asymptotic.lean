import A002956.ShortPartitions
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

open Filter Asymptotics
open scoped BigOperators

namespace A002956
noncomputable section

def degree (g : ℕ) := (9-g)/2

def moments : ℕ → List ℚ
  | 1 => [1,1,9,68,500]
  | 2 => [1,1,3,15]
  | 3 => [5/3,1,2,12]
  | 4 => [5/2,1,3]
  | 5 => [5,1,4]
  | 6 => [19/3,1]
  | 7 => [97/7,1]
  | 8 => [73/4]
  | 9 => [95/3]
  | _ => []

def delta (f : ℕ → ℝ) : ℕ → ℕ → ℝ
  | 0, m => f m
  | j+1, m => delta f j (m+1) - delta f j m

def quarterCost (g b : ℕ) := g - 1 + (if b = 0 then 0 else 2 * (1 + b/2))

def maxDefect (g : ℕ) := if g ≤ 1 then 7 else if g ≤ 3 then 5 else
  if g ≤ 5 then 3 else if g ≤ 7 then 1 else 0

theorem defect_cutoff {g b : ℕ} (hg : 1 ≤ g) :
    quarterCost g b < 9 ↔ g ≤ 9 ∧ b ≤ maxDefect g := by
  unfold quarterCost maxDefect
  split_ifs <;> omega

theorem degree_precision {g : ℕ} (hg : 1 ≤ g) (hG : g ≤ 9) :
    9 ≤ (g-1) + 2*(degree g+1) := by unfold degree; omega

theorem row_length {g : ℕ} (hg : 1 ≤ g) (hG : g ≤ 9) :
    (moments g).length = degree g + 1 := by interval_cases g <;> rfl

def elementaryPart (g m : ℕ) : ℝ :=
  let t := 24*(m:ℝ)-g
  let x := Real.pi * Real.sqrt (g*t) / 6
  let series := ∑ h ∈ Finset.range (degree g + 1),
    (-1:ℝ)^h / (Nat.factorial h * (8*x)^h) *
      ∏ i ∈ Finset.range h, (((g:ℝ)+2)^2 - (2*((i:ℝ)+1)-1)^2)
  2 * Real.pi * ((g:ℝ)/t)^(((g:ℝ)+2)/4) * Real.exp x /
    Real.sqrt (2*Real.pi*x) * series

def partitionPart (g m : ℕ) : ℝ := partitions g m

def formulaRow (P : ℕ → ℕ → ℝ) (g n : ℕ) : ℝ :=
  if g ∣ n then (Nat.totient (n/g) : ℝ) *
    ∑ j ∈ Finset.range (degree g + 1),
      (((moments g)[j]?.getD 0 : ℚ) : ℝ) * delta (P g) j (n/g)
  else 0

def localRow (g n : ℕ) : ℝ :=
  if g ∣ n then (Nat.totient (n/g) : ℝ) *
    ∑ b ∈ Finset.range (maxDefect g + 1), (localCount g b (n/g) : ℝ)
  else 0

def rows := Finset.Icc 1 9
def total (row : ℕ → ℕ → ℝ) (n : ℕ) : ℝ := ∑ g ∈ rows, row g n
def E := total (formulaRow partitionPart)
def F := total (formulaRow elementaryPart)
def actual (n : ℕ) : ℝ := a n
def scale (n : ℕ) : ℝ := (Nat.totient n : ℝ) * partitions 1 n
def rate (n : ℕ) : ℝ := 1 / (n:ℝ)^(9/4:ℝ)
def remainderScale (n : ℕ) : ℝ := scale n * rate n

/-- Weighted error of one forward difference evaluated at a fixed shift. -/
def weightedError (g : ℕ) (f h : ℕ → ℝ) (j s n : ℕ) : ℝ :=
  if g ∣ n then (Nat.totient (n/g) : ℝ) *
    (delta f j (n/g+s) - delta h j (n/g+s)) else 0

theorem weighted_succ (g : ℕ) (f h : ℕ → ℝ) (j s n : ℕ) :
    weightedError g f h (j+1) s n =
      weightedError g f h j (s+1) n - weightedError g f h j s n := by
  by_cases hd : g ∣ n
  · simp only [weightedError, if_pos hd, delta, Nat.add_assoc]
    ring
  · simp [weightedError, hd]

theorem differences_from_shifts {g m : ℕ} {f h R : ℕ → ℝ}
    (base : ∀ s ≤ m, weightedError g f h 0 s =O[atTop] R)
    (j s : ℕ) (bound : s+j ≤ m) : weightedError g f h j s =O[atTop] R := by
  induction j generalizing s with
  | zero => exact base s (by omega)
  | succ j ih =>
    simpa only [← weighted_succ] using
      (ih (s+1) (by omega)).sub (ih s (by omega))

theorem formula_row_from_shifts {g : ℕ} {P Q : ℕ → ℕ → ℝ} {R : ℕ → ℝ}
    (base : ∀ s ≤ degree g, weightedError g (P g) (Q g) 0 s =O[atTop] R) :
    (fun n => formulaRow P g n - formulaRow Q g n) =O[atTop] R := by
  have h (j : ℕ) (hj : j ∈ Finset.range (degree g+1)) :
      (fun n => (((moments g)[j]?.getD 0 : ℚ) : ℝ) *
        weightedError g (P g) (Q g) j 0 n) =O[atTop] R :=
    (differences_from_shifts base j 0 (by have := Finset.mem_range.mp hj; omega)).const_mul_left _
  convert IsBigO.sum h using 1
  funext n
  by_cases hd : g ∣ n
  · simp only [formulaRow, weightedError, if_pos hd, Nat.add_zero, Finset.mul_sum,
      ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro j _
    ring
  · simp [formulaRow, weightedError, hd]

theorem scale_le_local {n : ℕ} (hn : 2≤n) : scale n ≤ 3 * total localRow n := by
  have hz (g : ℕ) : 0 ≤ localRow g n := by unfold localRow; split <;> positivity
  have hrow : localRow 1 n ≤ total localRow n :=
    Finset.single_le_sum (fun g _ => hz g) (show 1 ∈ rows by decide)
  have hterm : (localCount 1 0 n : ℝ) ≤
      ∑ b ∈ Finset.range (maxDefect 1 + 1), (localCount 1 b n : ℝ) :=
    Finset.single_le_sum (fun b _ => Nat.cast_nonneg _) (by decide : 0 ∈ Finset.range (maxDefect 1+1))
  simp [localRow, Nat.div_one] at hrow
  have hpart : (partitions 1 n : ℝ) ≤ 3 * (localCount 1 0 n : ℝ) := by
    exact_mod_cast partition_le_three_local hn
  unfold scale
  calc
    _ ≤ (Nat.totient n : ℝ) * (3 * (localCount 1 0 n : ℝ)) :=
      mul_le_mul_of_nonneg_left hpart (by positivity)
    _ ≤ 3 * total localRow n := by
      have hh := mul_le_mul_of_nonneg_left hterm (show 0 ≤ (Nat.totient n:ℝ) by positivity)
      linarith

/-- A localization error tending to zero relative to the partition scale is
enough to absorb the normalizing factor. -/
theorem leadingLower_of_localization
    (h : (fun n => actual n - total localRow n) =O[atTop] remainderScale) :
    scale =O[atTop] actual := by
  obtain ⟨C,hC,hb⟩ := isBigO_iff'.mp h
  apply isBigO_iff.mpr
  refine ⟨6, ?_⟩
  have growth : Tendsto (fun n : ℕ => (n:ℝ)^(9/4:ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0:ℝ)<9/4)).comp tendsto_natCast_atTop_atTop
  filter_upwards [hb, growth.eventually (eventually_ge_atTop (6*C)), eventually_ge_atTop (2:ℕ)]
    with n hh hlarge hn
  change 6*C ≤ (n:ℝ)^(9/4:ℝ) at hlarge
  have hp : 0 < (n:ℝ)^(9/4:ℝ) := Real.rpow_pos_of_pos (by exact_mod_cast (show 0<n by omega)) _
  have hs : 0 ≤ scale n := by unfold scale; positivity
  have ha : 0 ≤ actual n := by unfold actual; positivity
  have hr : 0 ≤ rate n := by unfold rate; positivity
  have hc : C * rate n ≤ 1/6 := by
    rw [rate, mul_one_div, div_le_iff₀ hp]; linarith
  simp only [Real.norm_eq_abs, remainderScale, abs_mul, abs_of_nonneg hs, abs_of_nonneg hr] at hh
  have hdiff := (neg_le_abs (actual n - total localRow n)).trans hh
  have hm := mul_le_mul_of_nonneg_right hc hs
  have hscale := scale_le_local hn
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hs, abs_of_nonneg ha]
  linarith

/-- Three estimates for the nine-row reduction, proved in Deep.recover_estimates. -/
structure Estimates : Prop where
  localization : (fun n => actual n - total localRow n) =O[atTop] remainderScale
  localExpansion : ∀ g ∈ rows,
    (fun n => localRow g n - formulaRow partitionPart g n) =O[atTop] remainderScale
  partitionReplacement : ∀ g ∈ rows, ∀ s ≤ degree g,
    weightedError g (partitionPart g) (elementaryPart g) 0 s =O[atTop] remainderScale

theorem combine_rows {u v : ℕ → ℕ → ℝ} {R : ℕ → ℝ}
    (h : ∀ g ∈ rows, (fun n => u g n - v g n) =O[atTop] R) :
    (fun n => total u n - total v n) =O[atTop] R := by
  simpa only [total, Finset.sum_sub_distrib] using IsBigO.sum h

theorem absolute_errors (h : Estimates) :
    (fun n => actual n - E n) =O[atTop] remainderScale ∧
    (fun n => actual n - F n) =O[atTop] remainderScale := by
  have hp := h.localization.add (combine_rows h.localExpansion)
  have he : (fun n => actual n - E n) =O[atTop] remainderScale := by
    simpa only [E, sub_add_sub_cancel] using hp
  refine ⟨he, ?_⟩
  simpa only [E, F, sub_add_sub_cancel] using he.add (combine_rows (fun g hg => formula_row_from_shifts (h.partitionReplacement g hg)))

def relError (f : ℕ → ℝ) (n : ℕ) : ℝ := |actual n - f n| / actual n

theorem relative_rate {f : ℕ → ℝ}
    (h : (fun n => actual n - f n) =O[atTop] remainderScale)
    (hl : scale =O[atTop] actual) : relError f =O[atTop] rate := by
  have h' := h.trans (hl.mul (isBigO_refl rate atTop))
  obtain ⟨C,hC,hb⟩ := isBigO_iff'.mp h'
  apply isBigO_iff.mpr
  refine ⟨C, ?_⟩
  filter_upwards [hb, eventually_ge_atTop (1:ℕ)] with n hh hn
  have ha : 0 < actual n := by unfold actual; exact_mod_cast a_pos (show 0 < n by omega)
  have hr : 0 ≤ rate n := by unfold rate; positivity
  simp only [Real.norm_eq_abs, abs_mul, abs_of_nonneg ha.le, abs_of_nonneg hr] at hh
  rw [Real.norm_eq_abs, relError, abs_of_nonneg (div_nonneg (abs_nonneg _) ha.le),
    Real.norm_eq_abs, abs_of_nonneg hr, div_le_iff₀ ha]
  linarith

/-- The extra quarter power absorbs every fixed positive implied constant. -/
theorem strict_target {err : ℕ → ℝ} (h : err =O[atTop] rate) :
    ∀ᶠ n : ℕ in atTop, |err n| < 1/(n:ℝ)^2 := by
  obtain ⟨C,_,hC⟩ := isBigO_iff'.mp h
  have grow : Tendsto (fun n : ℕ => (n:ℝ)^(1/4:ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/4)).comp tendsto_natCast_atTop_atTop
  filter_upwards [hC, grow.eventually (eventually_gt_atTop C), eventually_ge_atTop (1:ℕ)]
    with n hh hc hn
  have hn' : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hpow : (n:ℝ)^(9/4:ℝ) = (n:ℝ)^2 * (n:ℝ)^(1/4:ℝ) := by
    rw [show (9/4:ℝ) = 2 + 1/4 by norm_num, Real.rpow_add hn', Real.rpow_two]
  simp only [Real.norm_eq_abs, rate, abs_of_nonneg (by positivity : 0 ≤ 1/(n:ℝ)^(9/4:ℝ))] at hh
  apply lt_of_le_of_lt hh
  rw [hpow, mul_one_div, div_lt_div_iff₀ (by positivity) (by positivity)]
  change C < (n:ℝ)^(1/4:ℝ) at hc
  nlinarith [mul_lt_mul_of_pos_left hc (sq_pos_of_pos hn')]

def Target (f : ℕ → ℝ) : Prop := ∃ N : ℕ, ∀ n ≥ N, relError f n < 1/(n:ℝ)^2

theorem target_of_absolute {f : ℕ → ℝ}
    (hloc : (fun n => actual n - total localRow n) =O[atTop] remainderScale)
    (habs : (fun n => actual n - f n) =O[atTop] remainderScale) : Target f := by
  apply eventually_atTop.1
  filter_upwards [strict_target (relative_rate habs (leadingLower_of_localization hloc))] with n hn
  exact lt_of_le_of_lt (le_abs_self _) hn

/-- The partition approximation needs only the two combinatorial estimates. -/
theorem partition_target
    (hloc : (fun n => actual n - total localRow n) =O[atTop] remainderScale)
    (hrows : ∀ g ∈ rows, (fun n => localRow g n - formulaRow partitionPart g n) =O[atTop] remainderScale) :
    Target E := by
  apply target_of_absolute hloc
  simpa only [E, sub_add_sub_cancel] using hloc.add (combine_rows hrows)

theorem targets_of_estimates (h : Estimates) : Target E ∧ Target F :=
  ⟨target_of_absolute h.localization (absolute_errors h).1,
   target_of_absolute h.localization (absolute_errors h).2⟩

end
end A002956
