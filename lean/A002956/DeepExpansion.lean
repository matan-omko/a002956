import A002956.DeepDifference
import A002956.DeepCoefficients
import A002956.DeepLocalization

namespace A002956.Deep
open Elementary Filter Asymptotics
noncomputable section

/-- Truncate the fixed-color partition expansion at arbitrary depth d. -/
def basis (g d m : ℕ) := Polar.scale g m * Watson.series g d (X g m)

theorem basis_nine {g : ℕ} (_hg : g∈rows) :
    basis g (degree g) =ᶠ[atTop] elementaryPart g := by
  filter_upwards with m
  rw [basis,Watson.series_formula,Polar.elementary_eq]
  rfl

theorem replace_shift {g d : ℕ} (hg : 0<g) (s : ℕ) :
    (fun q => partitionPart g (q+s)-basis g d (q+s)) =O[atTop] unitRate g (d+1) := by
  have hwin (q : ℕ) (hq : 1≤q) :
      q ≤ q+s ∧ ((q+s:ℕ):ℝ) ≤ (q:ℝ)+(s:ℝ)*Real.sqrt q := by
    refine ⟨Nat.le_add_right _ _,?_⟩
    have hs := Real.one_le_sqrt.mpr (show (1:ℝ)≤q by exact_mod_cast hq)
    push_cast
    nlinarith [mul_le_mul_of_nonneg_left hs (show (0:ℝ)≤s by positivity)]
  obtain ⟨D,hD,hb⟩ := window hg (fun q => q+s) s (by positivity) hwin
  obtain ⟨C,hC,htr⟩ := AllColors.partition_estimate hg d
  apply isBigO_iff.mpr
  refine ⟨C*D,?_⟩
  filter_upwards [hb,(tendsto_add_atTop_nat s).eventually htr,
    eventually_gt_atTop (0:ℕ)] with q hq he hp
  have qp : (0:ℝ)<q := by exact_mod_cast hp
  have hf : (q:ℝ)^(((d:ℝ)+1)/2) ≤ ((q+s:ℕ):ℝ)^(((d:ℝ)+1)/2) :=
    Real.rpow_le_rpow qp.le (by exact_mod_cast Nat.le_add_right q s) (by positivity)
  have hn : 0≤partitionPart g (q+s) := Nat.cast_nonneg _
  have hs := he.trans (div_le_div_of_nonneg_left (mul_nonneg hC.le hn) (by positivity) hf)
  rw [unitRate,Real.norm_eq_abs,Real.norm_of_nonneg (by unfold partitionPart; positivity),
    Nat.cast_add,Nat.cast_one,Real.rpow_add qp,← mul_div_assoc,le_div_iff₀ (by positivity)]
  rw [mul_comm ((q:ℝ)^colorOrder g),←mul_assoc]
  have hh := (le_div_iff₀ (Real.rpow_pos_of_pos qp _)).mp hs
  apply (mul_le_mul_of_nonneg_right hh (by positivity : 0≤(q:ℝ)^colorOrder g)).trans
  rw [mul_assoc,mul_assoc]
  exact mul_le_mul_of_nonneg_left hq hC.le

theorem replace_at {g L d : ℕ} (hg : 0<g) (hd : L ≤ g-1+2*(d+1)) (j s : ℕ) :
    weightedError g (partitionPart g) (basis g d) j s =O[atTop] err L := by
  induction j generalizing s with
  | zero => exact weight_rate hg hd (replace_shift hg s)
  | succ j ih =>
    simpa only [show weightedError g (partitionPart g) (basis g d) (j+1) s =
      fun n => weightedError g (partitionPart g) (basis g d) j (s+1) n -
        weightedError g (partitionPart g) (basis g d) j s n from funext (weighted_succ _ _ _ _ _)]
      using (ih (s+1)).sub (ih s)

theorem replace_rate {g L d : ℕ} (hg : 0<g) (hd : L ≤ g-1+2*(d+1)) (j : ℕ) :
    weightedError g (partitionPart g) (basis g d) j 0 =O[atTop] err L :=
  replace_at hg hd j 0

end
end A002956.Deep

namespace A002956.Deep
open Finset Filter Asymptotics DeepProfile
noncomputable section

def row (L : ℕ) (P : ℕ → ℕ → ℝ) (g n : ℕ) :=
  weight g (fun q => ∑ j ∈ range ((L-g)/2+1), (coeff g j:ℝ)*delta (P g) j q) n

def series (L : ℕ) (P : ℕ → ℕ → ℝ) (n : ℕ) :=
  ∑ g ∈ Icc 1 L, row L P g n

def elementary (L g : ℕ) := basis g ((L-g)/2)

end
end A002956.Deep

namespace A002956.Deep
open Finset Filter Asymptotics DeepProfile
noncomputable section

/-- A single profile at any requested precision. -/
theorem profile {g L d : ℕ} (hg : 0<g) (hd : L ≤ g-1+2*(d+1)) (b : ℕ) :
    weight g (fun q => (localCount g b q:ℝ) -
      (∑ i ∈ range (d+1), (DeepNewton.coeff (stencil g b) i:ℝ) *
        delta (partitionPart g) i q) / (g:ℝ)) =O[atTop] err L := by
  have h := ((local_weighted hg b (L+1)).trans (z_err L)).add
    ((weight_rate hg hd (newton_rate hg b d)).const_mul_left (g:ℝ)⁻¹)
  refine h.congr_left fun n => ?_
  by_cases he : g ∣ n <;> simp only [weight,he,ite_true,ite_false] <;> ring

theorem row_rate {g L : ℕ} (h : g ∈ Icc 1 L) :
    (fun n => localRow L g n - row L partitionPart g n) =O[atTop] err L := by
  obtain ⟨hg,hl⟩ := mem_Icc.mp h
  let d := (L-g)/2
  have hd : L ≤ g-1+2*(d+1) := by unfold d; omega
  have hr := IsBigO.sum (s:=kept L g) (fun b _ => profile hg hd b)
  refine hr.congr_left fun n => ?_
  by_cases he : g ∣ n
  · simp only [weight,localRow,row,he,ite_true,← mul_sum,sum_sub_distrib,← sum_div,
      ← mul_sub]
    congr 2
    rw [sum_comm,sum_div]
    apply sum_congr rfl
    intro j hj
    have hj' := mem_range.mp hj
    rw [stable (L:=L) hg (by unfold d at hj'; omega),Rat.cast_div,Rat.cast_sum,Rat.cast_natCast,
      ← sum_mul,div_mul_eq_mul_div]
  · simp [weight,localRow,row,he]

theorem replace_row {g L : ℕ} (h : g ∈ Icc 1 L) :
    (fun n => row L partitionPart g n - row L (elementary L) g n) =O[atTop] err L := by
  obtain ⟨hg,hl⟩ := mem_Icc.mp h
  let d := (L-g)/2
  have hd : L ≤ g-1+2*(d+1) := by unfold d; omega
  have hr := IsBigO.sum (s:=range (d+1)) (fun j _ =>
    (replace_rate hg hd j).const_mul_left (coeff g j:ℝ))
  refine hr.congr_left fun n => ?_
  by_cases he : g ∣ n
  · simp only [weightedError,weight,row,he,ite_true,add_zero,elementary,← mul_sub,← sum_sub_distrib,mul_sum]
    apply sum_congr rfl
    intro j _
    ring
  · simp [weightedError,weight,row,he]

/-- The same rational coefficients work simultaneously at every finite depth. -/
theorem expansion (L : ℕ) (hL : 0<L) :
    (fun n => actual n - series L partitionPart n) =O[atTop] err L ∧
    (fun n => actual n - series L (elementary L) n) =O[atTop] err L := by
  have exactPart := (localization L hL).add (IsBigO.sum (s:=Icc 1 L) (fun _ h => row_rate h))
  have e : (fun n => actual n - series L partitionPart n) =O[atTop] err L := by
    simpa only [localSum,series,sum_sub_distrib,sub_add_sub_cancel] using exactPart
  refine ⟨e,?_⟩
  simpa only [series,sum_sub_distrib,sub_add_sub_cancel] using
    e.add (IsBigO.sum (s:=Icc 1 L) (fun _ h => replace_row h))

end
end A002956.Deep
