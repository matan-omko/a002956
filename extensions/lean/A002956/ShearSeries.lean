import A002956.DefectSignCore

namespace A002956.Shear
open Deep DeepProfile PowerSeries
noncomputable section

private theorem expand (s : ℤ) (p : List ℤ) :
    atShift (descending s p) = binomialSeries ℤ s * Cubic.horner (binomialSeries ℤ (-1:ℤ)) p := by
  induction p generalizing s with
  | nil => simp [descending,atShift,Cubic.horner]
  | cons a p ih =>
    change C ℤ a * binomialSeries ℤ s + atShift (descending (s-1) p) = _
    rw [ih,sub_eq_add_neg,binomialSeries_add,Cubic.horner,mul_add,mul_assoc]
    simp [mul_comm]

theorem defect_expand (g b : ℕ) :
    Deep.defectTerm g b = binomialSeries ℤ (b:ℤ) *
      Cubic.horner (binomialSeries ℤ (-1:ℤ)) (Transfer.rowPoly g b) :=
  expand _ _

theorem coeff_move (s : ℤ) (j : ℕ) :
    (↑(j+1:ℕ) : ℤ) * PowerSeries.coeff ℤ (j+1) (binomialSeries ℤ s) =
      s * Ring.choose (s-1) j := by
  rw [binomialSeries_coeff,zsmul_eq_mul,mul_one]
  simpa [nsmul_eq_mul] using Ring.choose_smul_choose (n:=j+1) (k:=1) s (by omega)

end
end A002956.Shear
