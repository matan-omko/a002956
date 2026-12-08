import Retained
import WindowEval
import A002956.ProfileRowCheck
import A002956.ProfileRowKernel

namespace A002956.GeometricSieve
open Correction Finset
noncomputable section
variable {g m n b : ℕ}

theorem retained_radius (hg : g ∈ Correction.rows m n) (hb : b ∈ insert 0 (defects m g)) :
    g*(1+b) ≤ 2*m := by
  have hm := (row_mem hg).2.2
  have ht : g*b ≤ m := by
    rcases mem_insert.mp hb with rfl|hb
    · simp
    · exact defect_le hb
  linarith

/-- The signed polynomial expansion is exactly the unrestricted positive
profile count. The zero defect contributes its entire kernel multiplicity. -/
theorem window_profile (hn : m^2 ≤ n) (hs : 2*m<n) :
    Leading.main n * W m n =
      ∑ g ∈ Correction.rows m n, ((n/g).totient:ℝ) *
        ∑ b ∈ insert 0 (defects m g), (ProfileRow.count g b (n/g):ℝ)/(g:ℝ) := by
  have hnp : 0<n := by omega
  have hm : 0 < Leading.main n := by
    have ht := Nat.totient_pos.mpr hnp
    unfold Leading.main
    positivity
  rw [W,window,mul_sum]
  apply sum_congr rfl
  intro g hg
  obtain ⟨gp,gd,_⟩ := row_mem hg
  have hq := Nat.div_pos (Nat.le_of_dvd hnp gd) gp
  have he : 0 ∉ defects m g := by simp [defects]
  have hrow : (∑ b ∈ defects m g, signedDefect (fun g k => (partitions g k:ℝ)) n g b) =
      ∑ b ∈ defects m g, (ProfileRow.count g b (n/g):ℝ) := by
    apply sum_congr rfl
    intro b hb
    have hr : 2*b < n/g := by
      apply Nat.lt_of_mul_lt_mul_left (a:=g)
      rw [Nat.mul_div_cancel' gd]
      linarith [defect_le hb]
    rw [signed_eval _ hn hg hb,ProfileRow.defect_count gp hr]
    rfl
  rw [hrow,← Finset.sum_div,sum_insert he,ProfileRow.zero_count gp hq,Nat.cast_mul,rowWeight]
  field_simp; ring

end
end A002956.GeometricSieve
