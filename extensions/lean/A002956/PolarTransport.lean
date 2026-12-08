import A002956.PolarCoords
import A002956.StabilizeStage

namespace A002956.Shape
open CoreTypes Records Finset Descent
noncomputable section

variable {n p e L cost bound r : ℕ} {Y : Finset (Fin n)}

theorem coord_sum (hd : p∣n) (U : Finset (Fin n)) :
    (foldMap hd (∑ i∈U,horiz p i,∑ i∈U,colour n p i)).2 = ∑ i∈U,(i.val:ZMod n) := by
  rw [← sum_point,map_sum,Prod.snd_sum]
  simp_rw [fold_coord]

/-- Send the stabilized subgroup along the cylinder map (w,t) ↦ (w,w+p·t).
The selected labels are exactly the original ones in the second coordinate. -/
theorem transport (hd : p∣n) (few : 2*r*cost≤e)
    (short : cost*L<p) (expense : cost*L*n≤e^2*p)
    (bd : ∀ i∈Y, |horiz p i|≤(L:ℤ))
    (band : StableBand (horiz p) (colour n p) Y L cost bound r) :
    Nonempty (CylinderData p e Y) := by
  obtain ⟨K,C,X,lo,hi,d,_,_,dp,step,csub,_,xsub,small,pts,wide,fills,lb,ub⟩ := band
  have sub : C ⊆ Y \ X := fun i hi => mem_sdiff.mpr
    ⟨csub hi,fun hx => (mem_sdiff.mp (xsub hx)).2 hi⟩
  refine ⟨{
    Γ := K.map (foldMap hd)
    E := Y \ X
    sub := sdiff_subset
    few := (Nat.mul_le_mul_left 2 small).trans (by rwa [← mul_assoc])
    d := d
    pos := dp
    step := ⟨_,AddSubgroup.mem_map.mpr ⟨_,step,rfl⟩⟩
    kernel := coord_kernel hd K
    L := L
    lift := ?_
    a := lo
    b := hi
    wide := by omega
    K := cost*L
    low := by rw [Nat.cast_mul]; exact (abs_le.mp lb).1
    high := by rw [Nat.cast_mul]; exact (abs_le.mp ub).2
    short := short
    cost := expense
    full := ?_ }⟩
  · intro i hi he
    have hx : i∈X := by by_contra h; exact he (mem_sdiff.mpr ⟨hi,h⟩)
    exact ⟨_,AddSubgroup.mem_map.mpr ⟨_,pts i hx,fold_coord hd i⟩,bd i hi⟩
  · intro w hlo hhi x h
    obtain ⟨⟨a,t⟩,hk,hg⟩ := AddSubgroup.mem_map.mp h
    change (a,(a:ZMod n)+verticalMap hd t)=(w,x) at hg
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj hg
    obtain ⟨U,hu,ne,hw,ht⟩ := fills _ hlo hhi _ hk
    refine ⟨U,hu.trans sub,ne,?_⟩
    rw [← coord_sum hd,hw,ht]
    rfl

end
end A002956.Shape
