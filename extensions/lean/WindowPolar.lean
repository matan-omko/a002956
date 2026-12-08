import WindowHorner

namespace A002956.Correction
noncomputable section
open Finset Shear PositiveStencil
open scoped Classical
variable {m n g b : ℕ}

theorem signed_bessel (hn : m^2 ≤ n) (hg : g ∈ rows m n)
    (hb : b ∈ defects m g) (j : ℕ) :
    signedDefect (fun a k => bessel a j (partitions a j) ((k:ℝ)-a/24)) n g b =
      defectTerm n g b j := by
  letI : NeZero g := ⟨(row_mem hg).1.ne'⟩
  let f := bessel g j (partitions g j)
  let y := ((n/g:ℕ):ℝ) + b - (g:ℝ)/24
  let F := fun i : ℕ => f (y-i)
  rw [signedDefect,defectTerm]
  apply Eq.trans _ ((test_signed (g:=g) (b:=b) F).symm.trans ((test_weight F).trans ?_))
  · apply sum_congr rfl
    intro w _
    by_cases hw : sign w = 0
    · simp [hw]
    · have he : Shear.mass w ≤ n/g+b := (no_underflow hn hg hb w hw).trans (Nat.le_add_right _ _)
      rw [Nat.cast_sub he,Nat.cast_add]
      unfold F y f
      congr 2
      ring
  · apply sum_congr rfl
    intro t _
    unfold F
    rw [test_cap,cap]
    have he : y - removed t.1 = center n g b (removed t.1) := by unfold y center; ring
    rw [he]

theorem polar_defect (hn : m^2 ≤ n) (hg : g ∈ rows m n) (hb : b ∈ defects m g) :
    signedDefect polar n g b =
    ∑ j ∈ range (g+1), if 24*j<g then defectTerm n g b j else 0 := by
  unfold signedDefect polar
  simp_rw [mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  by_cases hj : 24*j<g
  · simp only [if_pos hj]
    exact signed_bessel hn hg hb j
  · simp [hj]

theorem polar_window (hn : m^2 ≤ n) : window polar m n = full m n := by
  rw [window,full]
  apply sum_congr rfl
  intro g hg
  rw [sum_congr (s₁:=defects m g) rfl (fun b hb => polar_defect hn hg hb),
    sum_comm (s:=defects m g),polar,mul_sum,←sum_add_distrib,mul_sum]
  apply sum_congr rfl
  intro j _
  by_cases hj : 24*j<g
  · simp [saddle,hj,zeroTerm,center]
  · simp [saddle,hj]

end
end A002956.Correction
