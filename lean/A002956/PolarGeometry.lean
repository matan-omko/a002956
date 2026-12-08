import A002956.PolarTransport
import A002956.VerticalBand
import A002956.ShapeNumerics

namespace A002956.Shape
open CoreTypes Records Finset Descent
noncomputable section

/-- All quantified inputs of the geometric lemma follow from the size
estimates. The cylinder stages work in ℤ × ZMod (n/p) and the final
change of coordinates returns labels to ZMod n. -/
theorem geometry_of_numerics {n t : ℕ} [NeZero n] (h : Numerics n t) : Geometry n := by
  apply geometry_of_cylinders
  intro p hp hd hn Y _ large short _
  let L := rounds n*p/narrow n
  let cost := 8*(16*t^52)
  have tn : 0<t := lt_of_lt_of_le (by decide) h.big
  have np : 0<narrow n := lt_of_lt_of_le (Nat.pow_pos tn) h.narrow_le
  have lp : 0<L := Nat.div_pos hn np
  obtain ⟨few,small,expense,loss,_⟩ := final_bounds h hp hd hn
  have gn : 0<n/p := Nat.div_pos (Nat.le_of_dvd (NeZero.pos n) hd) (by omega)
  letI : NeZero (n/p) := ⟨gn.ne'⟩
  have bounds : ∀ s : ℕ, Y.card≤s+rounds n*cost →
      StageBounds s (Fintype.card (ZMod (n/p))) L (rounds n)
        (24*t^6) (128*(24*t^6)) (t^31) (16*t^52) := by
    intro s hs
    rw [ZMod.card]
    apply stage_bounds h (Nat.div_mul_cancel hd).symm gn lp (Nat.mul_div_le _ _)
    change 4*rounds n*cost≤SieveRates.scrap n at loss
    rw [mul_assoc] at loss
    omega
  have bd : ∀ i∈Y, |horiz p i| ≤ (L:ℤ) := fun i hi => horiz_bound np i (short i hi).2
  have nz : ∀ i∈Y, horiz p i ≠ 0 := fun i hi => horiz_ne (by omega) i (short i hi).1
  have band := band_of_bounds bounds (Nat.mul_le_mul_right _ (by decide : 6≤8))
    (coord_distinct hd Y) bd nz
  exact transport hd few small expense bd band

end
end A002956.Shape
