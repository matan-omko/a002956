import StateInterval
import Midrange
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Topology.Instances.Real.Lemmas

/-! # Geometry of a scalar observation interval

The two endpoints determine the Hausdorff distance and the errors of the
center and radius. For a recurrent profile with finitely many exceptions,
they can be read directly from two finite lists.
-/
namespace Joint
noncomputable section

/-- Endpoint error in the maximum norm is exactly the sum of the center
and radius errors. -/
theorem endpoint_diamond (a b c d : ℝ) :
    max |a-c| |b-d| = |(a+b)/2-(c+d)/2| + |(b-a)/2-(d-c)/2| := by
  let u := (a+b)/2-(c+d)/2
  let v := (b-a)/2-(d-c)/2
  have h : a-c = u-v := by unfold u v; ring
  have k : b-d = u+v := by unfold u v; ring
  change max |a-c| |b-d| = |u| + |v|
  rw [h,k]
  refine le_antisymm (max_le (abs_sub _ _) (abs_add_le _ _)) ?_
  rcases le_total 0 u with hu|hu <;> rcases le_total 0 v with hv|hv
  · rw [abs_of_nonneg hu,abs_of_nonneg hv]
    exact (le_abs_self _).trans (le_max_right _ _)
  · rw [abs_of_nonneg hu,abs_of_nonpos hv,← sub_eq_add_neg]
    exact (le_abs_self _).trans (le_max_left _ _)
  · rw [abs_of_nonpos hu,abs_of_nonneg hv]
    refine le_trans ?_ (le_max_left _ _)
    linarith [neg_le_abs (u-v)]
  · rw [abs_of_nonpos hu,abs_of_nonpos hv,← neg_add]
    exact (neg_le_abs _).trans (le_max_right _ _)

open Metric Set

private theorem Icc_approx {a b c d x r : ℝ} (hcd : c ≤ d)
    (ha : |a-c| ≤ r) (hb : |b-d| ≤ r) (hx : x ∈ Icc a b) :
    ∃ y ∈ Icc c d, dist x y ≤ r := by
  rcases hx with ⟨hl,hu⟩
  by_cases h : x < c
  · refine ⟨c,⟨le_rfl,hcd⟩,?_⟩
    rw [Real.dist_eq,abs_of_neg (sub_neg.mpr h)]
    linarith [(abs_le.mp ha).1]
  by_cases h' : d < x
  · refine ⟨d,⟨hcd,le_rfl⟩,?_⟩
    rw [Real.dist_eq,abs_of_pos (sub_pos.mpr h')]
    linarith [(abs_le.mp hb).2]
  exact ⟨x,⟨le_of_not_gt h,le_of_not_gt h'⟩,by rw [dist_self]; exact (abs_nonneg _).trans ha⟩

private theorem Icc_side {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d) :
    c-a ≤ hausdorffDist (Icc a b) (Icc c d) ∧ b-d ≤ hausdorffDist (Icc a b) (Icc c d) := by
  have ht := nonempty_Icc.mpr hcd
  have hf := hausdorffEdist_ne_top_of_nonempty_of_bounded
    (nonempty_Icc.mpr hab) ht isCompact_Icc.isBounded isCompact_Icc.isBounded
  constructor
  · apply le_trans _ (infDist_le_hausdorffDist_of_mem (left_mem_Icc.mpr hab) hf)
    apply (le_infDist ht).mpr
    intro y hy
    rw [Real.dist_eq]
    linarith [hy.1,neg_le_abs (a-y)]
  · apply le_trans _ (infDist_le_hausdorffDist_of_mem (right_mem_Icc.mpr hab) hf)
    apply (le_infDist ht).mpr
    intro y hy
    rw [Real.dist_eq]
    linarith [hy.2,le_abs_self (b-y)]

theorem hausdorff_Icc {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d) :
    hausdorffDist (Icc a b) (Icc c d) = max |a-c| |b-d| := by
  apply le_antisymm
  · refine hausdorffDist_le_of_mem_dist ((abs_nonneg _).trans (le_max_left _ _))
      (fun _ => Icc_approx hcd (le_max_left _ _) (le_max_right _ _)) ?_
    rw [abs_sub_comm a c,abs_sub_comm b d]
    exact fun _ => Icc_approx hab (le_max_left _ _) (le_max_right _ _)
  · have h := Icc_side hab hcd
    have k := Icc_side hcd hab
    rw [hausdorffDist_comm] at k
    exact max_le (abs_sub_le_iff.mpr ⟨k.1,h.1⟩) (abs_sub_le_iff.mpr ⟨h.2,k.2⟩)

variable {α : Type*} {W : ℕ → α} {f c lo hi : ℕ → ℝ}
  {N T : ℕ} {B : ℝ}

/-- Equality of the interval inclusion tests implies equality of endpoints. -/
private theorem ends_eq {a b c d : ℝ}
    (h : ∀ v r : ℝ, v-r ≤ a ∧ b ≤ v+r ↔ v-r ≤ c ∧ d ≤ v+r) :
    a = c ∧ b = d := by
  have p := (h ((a+b)/2) ((b-a)/2)).mp ⟨by linarith,by linarith⟩
  have q := (h ((c+d)/2) ((d-c)/2)).mpr ⟨by linarith,by linarith⟩
  constructor <;> linarith

/-- The conditional interval of a capped profile equals the interval
spanned by its finite list, including states absent from the finite window. -/
theorem list_endpoints (hr : Returns W c) (hc : ∀ n, |c n| ≤ B)
    (he : ∀ n v r, (∀ j, W j = W n → |v - c j| ≤ 2*r) ↔
      v - lo n ≤ 2*r ∧ hi n - v ≤ 2*r) (j : ℕ) :
    stateLo W (cap f c T) N (W j) = sInf (edgeSet W f lo N T j) ∧
    stateHi W (cap f c T) N (W j) = sSup (edgeSet W f hi N T j) := by
  obtain ⟨D,hD⟩ := cap_bounded f T hc
  have hb : ∀ i, N ≤ i → |cap f c T i| ≤ D := fun i _ => hD i
  obtain ⟨k,hk,hw,_⟩ := hr j N
  have hy : Realized W N (W j) := ⟨k,hk,hw.symm⟩
  apply ends_eq
  intro v r
  rw [← state_bounds_iff hb hy v r, ← edgeSet_iff hr he j v r]
  simp only [abs_sub_comm]

end
end Joint
