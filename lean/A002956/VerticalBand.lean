import A002956.VerticalRun
import A002956.ShapeProgression
import A002956.StabilizeIterate
import A002956.ShapeStageBounds

namespace A002956.Shape
open Finset
noncomputable section
variable {α G : Type*} [DecidableEq α] [AddCommGroup G] [Fintype G] [DecidableEq G]
  {w : α → ℤ} {t : α → G} {Y : Finset α} {B J M L D d cost : ℕ}

theorem hasRun_of_bounds (p : StageBounds Y.card (Fintype.card G) L d D B J M)
    (hc : 6*M≤cost) (hi : Vertical.Distinct Y w t)
    (bd : ∀ i∈Y, |w i|≤(L:ℤ)) (nz : ∀ i∈Y, w i≠0) :
    HasRun w t Y L cost (B^3) := by
  obtain ⟨H,A,u,z,e,m,hA,size,hb,he,hL,r⟩ := initialRun
    (fun H _ _ => horizontal α (G ⧸ H)) hi bd nz p.Dpos p.small p.dense p.room
      p.B_eq.ge p.Jpos p.horiz p.budget p.long p.vertical p.BJ
  exact ⟨H,A,u,z,e,m,hA,size.trans hc,hb,he,hL,r⟩

/-- Vertical switches, horizontal runs and subgroup descent all work on
the same set of labels. The numerical estimates are needed only while
the number of labels removed is at most d times the cost of a stage. -/
theorem band_of_bounds
    (bounds : ∀ s : ℕ, Y.card≤s+d*cost → StageBounds s (Fintype.card G) L d D B J M)
    (hc : 6*M≤cost) (hi : Vertical.Distinct Y w t)
    (bd : ∀ i∈Y, |w i|≤(L:ℤ)) (nz : ∀ i∈Y, w i≠0) :
    StableBand w t Y L cost (B^3) d := by
  have p := bounds Y.card (Nat.le_add_right _ _)
  have bp : 0<B := by rw [p.B_eq]; exact Nat.mul_pos (by decide) p.Dpos
  apply stabilize bd (Nat.pow_pos bp) p.bound
  intro V sub size
  exact hasRun_of_bounds (bounds V.card size) hc
    (fun i ha j hb => hi i (sub ha) j (sub hb))
    (fun i h => bd i (sub h)) (fun i h => nz i (sub h))

end
end A002956.Shape
