import Norming
import LinearClass

/-!
# Contractive interpolation on divisor boxes

The row matrix restricted to divisors is triangular with nonzero diagonal.
Thus the supported evaluation forms are unique. The resulting positive
projections remove exactly the rows outside their box and compose by gcd.
-/

namespace Minimax.Dictionary
open Finset
noncomputable section

variable (D : Dictionary)

/-- Triangular interpolation on the divisors of m. -/
theorem interpolate {m : ℕ} (hm : 0 < m) (f : ℕ → ℝ) :
    ∃ g, D.Linear {d | d ∣ m} g ∧ ∀ d, d ∣ m → f d = g d := by
  have aux (k : ℕ) : ∃ g, D.Linear {d | d ∣ m} g ∧ ∀ d, d ∣ m → d ≤ k → f d = g d := by
    induction k with
    | zero => exact ⟨0,D.linear_zero _,fun d hd h => (not_le_of_gt (Nat.pos_of_dvd_of_pos hd hm) h).elim⟩
    | succ k ih =>
      obtain ⟨g,hg,he⟩ := ih
      by_cases ht : k+1 ∣ m
      · let c := (f (k+1) - g (k+1)) / D.w (k+1) (k+1)
        refine ⟨_,hg.add ((D.linear_row ht).smul c),fun d hd hk => ?_⟩
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        rcases hk.eq_or_lt with rfl|hlt
        · rw [show c = _ by rfl, div_mul_cancel₀ _ (D.diag (Nat.succ_pos k)).ne']
          exact (add_sub_cancel _ _).symm
        · have hnd : ¬ k+1 ∣ d := fun h => not_le_of_gt hlt (Nat.le_of_dvd (Nat.pos_of_dvd_of_pos hd hm) h)
          simp [D.zero hnd, he d hd (by omega)]
      · exact ⟨g,hg,fun d hd hk => he d hd (Nat.le_of_lt_succ
          (lt_of_le_of_ne hk (fun e => ht (by simpa only [e] using hd))))⟩
  obtain ⟨g,hg,he⟩ := aux m
  exact ⟨g,hg,fun d hd => he d hd (Nat.le_of_dvd hm hd)⟩

/-- The value for m = 0 is the identity, since every integer divides 0. -/
def project (m : ℕ) : (ℕ → ℝ) →ₗ[ℝ] (ℕ → ℝ) :=
  LinearMap.pi fun n => if hm : 0 < m then (D.divisor_form hm n).choose else LinearMap.proj n

theorem project_bound {m : ℕ} (hm : 0 < m) (n : ℕ)
    (f : ℕ → ℝ) (C : ℝ) (h : ∀ d, d ∣ m → |f d| ≤ C) : |D.project m f n| ≤ C := by
  simp only [project,LinearMap.pi_apply,dif_pos hm]
  exact (D.divisor_form hm n).choose_spec.1 f C h

theorem project_row {m : ℕ} (hm : 0 < m) (d : ℕ) :
    D.project m (D.w d) = if d ∣ m then D.w d else 0 := by
  ext n
  split_ifs with hd
  · simp only [project,LinearMap.pi_apply,dif_pos hm]
    exact (D.divisor_form hm n).choose_spec.2 d hd
  · exact abs_nonpos_iff.mp (D.project_bound hm n (D.w d) 0 fun x hx => by
      rw [D.zero (show ¬d ∣ x from fun h => hd (dvd_trans h hx)),abs_zero])

theorem project_congr {m : ℕ} (hm : 0 < m) {f g : ℕ → ℝ}
    (he : ∀ d, d ∣ m → f d = g d) : D.project m f = D.project m g := by
  ext n
  exact box_congr (A := (LinearMap.proj n).comp (D.project m))
    (fun g C hb => D.project_bound hm n g C hb) he

theorem project_fixed {m : ℕ} (hm : 0 < m) {f : ℕ → ℝ} (hf : D.Linear {d | d ∣ m} f) :
    D.project m f = f := by
  obtain ⟨s,v,hs,rfl⟩ := hf
  rw [show (fun n => ∑ d ∈ s, v d * D.w d n) = ∑ d ∈ s, v d • D.w d by
    ext; simp [Finset.sum_apply],map_sum]
  exact sum_congr rfl fun d hd => by rw [map_smul,D.project_row hm,if_pos (show d ∣ m from hs hd)]

theorem project_linear {m : ℕ} (hm : 0 < m) (f : ℕ → ℝ) :
    D.Linear {d | d ∣ m} (D.project m f) := by
  obtain ⟨g,hg,he⟩ := D.interpolate hm f
  rwa [D.project_congr hm he,D.project_fixed hm hg]

theorem project_interpolates {m n : ℕ} (hm : 0 < m) (hn : n ∣ m) (f : ℕ → ℝ) :
    D.project m f n = f n := by
  obtain ⟨g,hg,he⟩ := D.interpolate hm f
  rw [D.project_congr hm he,D.project_fixed hm hg,he n hn]

theorem project_gcd {m r : ℕ} (hm : 0 < m) (hr : 0 < r) :
    (D.project m).comp (D.project r) = D.project (m.gcd r) := by
  have hg := Nat.gcd_pos_of_pos_left r hm
  apply LinearMap.ext
  intro f
  rw [LinearMap.comp_apply, ← D.project_congr hg (fun d hd =>
    D.project_interpolates hr (hd.trans (Nat.gcd_dvd_right m r)) f)]
  obtain ⟨s,v,hs,he⟩ := D.project_linear hr f
  rw [he,show (fun n => ∑ d ∈ s, v d * D.w d n) = ∑ d ∈ s, v d • D.w d by
    ext; simp [Finset.sum_apply],map_sum,map_sum]
  exact sum_congr rfl fun d hd => by
    simp [D.project_row hm,D.project_row hg,Nat.dvd_gcd_iff,show d ∣ r from hs hd]

theorem project_nonneg {m : ℕ} (hm : 0 < m) (f : ℕ → ℝ) (hf : ∀ d, d ∣ m → 0 ≤ f d)
    (n : ℕ) : 0 ≤ D.project m f n := by
  let C := ∑ d ∈ m.divisors, f d
  have h := D.project_bound hm n (C • D.w 1 - f) C (by
    intro d hd
    have hle : f d ≤ C := single_le_sum (f := f) (fun i hi => hf i (Nat.mem_divisors.mp hi).1)
      (Nat.mem_divisors.mpr ⟨hd,hm.ne'⟩)
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, D.one, mul_one, abs_of_nonneg (sub_nonneg.mpr hle)]
    exact sub_le_self _ (hf d hd))
  simp only [map_sub, map_smul, D.project_row hm, if_pos (one_dvd m), Pi.sub_apply, Pi.smul_apply,
    smul_eq_mul, D.one, mul_one] at h
  exact (sub_le_self_iff _).mp (abs_le.mp h).2

end
end Minimax.Dictionary
