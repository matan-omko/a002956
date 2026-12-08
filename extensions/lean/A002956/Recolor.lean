import A002956.Relaxed

namespace A002956.Balance
open Finset
noncomputable section
variable {g q b r n : ℕ}

structure Pairs (g q b r : ℕ) where
  x : Fin r → Fin (g*q)
  y : Fin r → Fin (g*q)
  xinj : Function.Injective x
  yinj : Function.Injective y
  apart : ∀ i j, x i ≠ y j
  gap : ∀ j, (y j).val=(x j).val+q
  high : ∀ j, (b:ℤ)<rep q (x j).val
  equal : ∀ j, rep q (y j).val=rep q (x j).val

namespace Pairs
variable (p : Pairs g q b r)

def tag (v : Counts (g*q)) (j : Fin r) := v (p.y j)%g
def Active (v : Counts (g*q)) (j : Fin r) := g ≤ v (p.x j)+p.tag v j

def paint (v : Counts (g*q)) (j : Fin r) (k : Fin g) : Counts (g*q) :=
  fun i => if i=p.x j then v i+p.tag v j-k.val else
    if i=p.y j then v i-p.tag v j+k.val else v i

theorem paint_x (v : Counts (g*q)) (j : Fin r) (k : Fin g) :
    p.paint v j k (p.x j)=v (p.x j)+p.tag v j-k.val := by simp [paint]

theorem paint_y (v : Counts (g*q)) (j : Fin r) (k : Fin g) :
    p.paint v j k (p.y j)=v (p.y j)-p.tag v j+k.val := by
  simp [paint,(p.apart j j).symm]

theorem tag_paint (v : Counts (g*q)) (j : Fin r) (k : Fin g) :
    p.tag (p.paint v j k) j=k.val := by
  rw [tag,paint_y,tag,show v (p.y j)-v (p.y j)%g = g*(v (p.y j)/g) by
    have := Nat.mod_add_div (v (p.y j)) g; omega,add_comm,Nat.add_mul_mod_self_left,
    Nat.mod_eq_of_lt k.isLt]

theorem active_paint (v : Counts (g*q)) (j : Fin r) (h : p.Active v j) (k : Fin g) :
    p.Active (p.paint v j k) = p.Active v := by
  funext i
  by_cases e : i=j
  · subst i
    simp only [Active,paint_x,tag_paint]
    unfold Active at h
    apply propext; omega
  · simp [Active,tag,paint,p.apart,Ne.symm (p.apart _ _),p.xinj.eq_iff,p.yinj.eq_iff,e]

theorem repaint (v : Counts (g*q)) (j : Fin r) (h : p.Active v j) (k l : Fin g) :
    p.paint (p.paint v j k) j l = p.paint v j l := by
  funext i
  have hh : p.tag v j≤v (p.y j) := Nat.mod_le _ _
  unfold Active at h
  by_cases hx : i=p.x j
  · subst i; rw [paint_x,tag_paint,paint_x,paint_x]; omega
  by_cases hy : i=p.y j
  · subst i; rw [paint_y,tag_paint,paint_y,paint_y]; omega
  simp [paint,hx,hy]

theorem reset (v : Counts (g*q)) (j : Fin r) (hg : 0<g) :
    p.paint v j ⟨p.tag v j,Nat.mod_lt _ hg⟩=v := by
  funext i
  have hh : p.tag v j≤v (p.y j) := Nat.mod_le _ _
  by_cases hx : i=p.x j
  · subst i; rw [paint_x]; simp
  by_cases hy : i=p.y j
  · subst i; rw [paint_y]; exact Nat.sub_add_cancel hh
  simp [paint,hx,hy]

theorem paint_sum (v : Counts (g*q)) (j : Fin r) (h : p.Active v j) (k : Fin g)
    (f : Fin (g*q) → ℤ) :
    (∑ i, f i*(p.paint v j k i:ℤ)) = (∑ i, f i*(v i:ℤ)) +
      (f (p.y j)-f (p.x j))*((k.val:ℤ)-p.tag v j) := by
  have hh : p.tag v j≤v (p.y j) := Nat.mod_le _ _
  unfold Active at h
  let z := (k.val:ℤ)-p.tag v j
  have e (i : Fin (g*q)) : f i*(p.paint v j k i:ℤ) =
      f i*(v i:ℤ) + (if i=p.y j then f i*z else 0) - (if i=p.x j then f i*z else 0) := by
    by_cases hx : i=p.x j
    · subst i; rw [paint_x,Nat.cast_sub (by omega),if_neg (p.apart j j),if_pos rfl]
      unfold z; push_cast; ring
    by_cases hy : i=p.y j
    · subst i; rw [paint_y,Nat.cast_add,Nat.cast_sub hh,if_pos rfl,if_neg hx]
      unfold z; ring
    simp [paint,hx,hy]
  simp only [e,sum_sub_distrib,sum_add_distrib,sum_ite_eq',mem_univ,if_true]
  unfold z; ring

theorem paint_ok (v : Pool g b q) (j : Fin r) (h : p.Active v.val j) (k : Fin g) :
    Eligible q b (p.paint v.val j k) := by
  have hl := p.high j
  have hy := p.equal j
  have hn : negativeMass q (p.paint v.val j k)=b := by
    rw [negativeMass,paint_sum _ _ _ h,hy,sub_self,zero_mul,add_zero]
    exact v.property.negative
  refine ⟨?_,hn,?_⟩
  · rw [signedTotal,paint_sum _ _ _ h,hy,sub_self,zero_mul,add_zero]
    exact v.property.total
  intro w hw nz div hz
  apply v.property.safe w _ nz div hz
  intro i
  by_cases hx : i=p.x j
  · subst i; rw [low_test hn hw hz _ hl]; exact Nat.zero_le _
  by_cases h' : i=p.y j
  · subst i; rw [low_test hn hw hz _ (by omega)]; exact Nat.zero_le _
  simpa only [paint,if_neg hx,if_neg h'] using hw i

theorem paint_weight (v : Counts (g*q)) (j : Fin r) (h : p.Active v j) (k : Fin g) :
    weight (p.paint v j k) + p.tag v j*q = weight v + k.val*q := by
  have hh := p.paint_sum v j h k (fun i => (i.val:ℤ))
  rw [p.gap,Nat.cast_add,add_sub_cancel_left] at hh
  apply Int.ofNat_inj.mp
  unfold weight
  push_cast
  rw [hh]; ring

end Pairs
end
end A002956.Balance
