import A002956.PolarDescend
import A002956.VerticalPopular

namespace A002956.Shape
open CoreTypes Records Finset Descent
noncomputable section

variable {n p : ℕ}

def horiz (p : ℕ) (i : Fin n) : ℤ := rep p i.val
def colour (n p : ℕ) (i : Fin n) : ZMod (n/p) := turns p i.val

def verticalMap (hd : p∣n) : ZMod (n/p) →+ ZMod n :=
  ZMod.lift (n/p) ⟨p • Int.castAddHom (ZMod n), by
    change p • (((n/p : ℕ):ℤ):ZMod n) = 0
    rw [Int.cast_natCast,nsmul_eq_mul,← Nat.cast_mul,Nat.mul_div_cancel' hd,
      ZMod.natCast_self]⟩

theorem verticalMap_int (hd : p∣n) (z : ℤ) :
    verticalMap hd (z:ZMod (n/p)) = (p:ZMod n)*(z:ZMod n) := by
  unfold verticalMap
  rw [ZMod.lift_coe]
  exact nsmul_eq_mul p (z:ZMod n)

def foldMap (hd : p∣n) : ℤ × ZMod (n/p) →+ ℤ × ZMod n where
  toFun z := (z.1,(z.1:ZMod n)+verticalMap hd z.2)
  map_zero' := by simp
  map_add' := by intros; simp; abel

theorem fold_coord (hd : p∣n) (i : Fin n) :
    foldMap hd (horiz p i, colour n p i) = (horiz p i,(i.val:ZMod n)) := by
  refine Prod.ext rfl ?_
  change ((horiz p i:ℤ):ZMod n)+verticalMap hd (turns p i.val:ZMod (n/p)) = (i.val:ZMod n)
  rw [← Int.cast_natCast (turns p i.val),verticalMap_int]
  simp [horiz,rep]

theorem coord_distinct [NeZero n] (hd : p∣n) (Y : Finset (Fin n)) :
    Vertical.Distinct Y (horiz p) (colour n p) := by
  intro i _ j _ hw ht
  have he := congrArg (foldMap hd) (Prod.ext hw ht :
    (horiz p i,colour n p i)=(horiz p j,colour n p j))
  rw [fold_coord,fold_coord,Prod.mk.injEq] at he
  have hv := congrArg ZMod.val he.2
  apply Fin.ext
  simpa [ZMod.val_natCast,Nat.mod_eq_of_lt i.isLt,Nat.mod_eq_of_lt j.isLt] using hv

theorem coord_kernel (hd : p∣n) (K : AddSubgroup (ℤ × ZMod (n/p))) (w : ℤ)
    (hw : (w,(0:ZMod n))∈K.map (foldMap hd)) : (p:ℤ)∣w := by
  obtain ⟨⟨a,r⟩,_,he⟩ := AddSubgroup.mem_map.mp hw
  change (a,(a:ZMod n)+verticalMap hd r)=(w,0) at he
  obtain ⟨rfl,hev⟩ := Prod.mk.inj he
  obtain ⟨z,rfl⟩ := ZMod.intCast_surjective r
  rw [verticalMap_int] at hev
  have hz := congrArg (ZMod.castHom hd (ZMod p)) hev
  rw [map_add,map_intCast,map_mul,map_natCast,ZMod.natCast_self,zero_mul,add_zero,map_zero] at hz
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hz

theorem horiz_ne (hp : 0<p) (i : Fin n) (h : i.val%p≠0) : horiz p i ≠ 0 := by
  rw [horiz,rep_eq_centered]
  have := Nat.mod_lt i.val hp
  split <;> omega

theorem horiz_bound (hn : 0<narrow n) (i : Fin n)
    (h : (narrow n:ℤ)*|rep p i.val| ≤ (rounds n:ℤ)*p) :
    |horiz p i| ≤ (↑(rounds n*p/narrow n):ℤ) := by
  unfold horiz
  rw [← Int.natCast_natAbs] at h ⊢
  norm_cast at h ⊢
  exact (Nat.le_div_iff_mul_le hn).mpr (by rwa [mul_comm])

end
end A002956.Shape
