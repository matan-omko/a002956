import A002956.Differences
import A002956.Growth

namespace A002956.Differences
open Sieve Finset LiftedParts
noncomputable section

def wt {g N : ℕ} (i : Fin N × Fin g) := i.1.val+1

/-- All arguments up to N can use one fixed alphabet. This matters when
taking differences of partition counts originally defined on different types. -/
theorem fixed {g N s : ℕ} (hs : s≤N) :
    R (@wt g N) ∅ s = partitionPart g s := by
  let I := Fin s × Fin g
  let J := Fin N × Fin g
  let f (i : Fin s × Fin g) : Fin N × Fin g :=
    (⟨partSize i.1-1,by have := i.1.isLt; have := size_pos i.1; unfold partSize; split <;> omega⟩,i.2)
  have hf (i : Fin s × Fin g) : wt (f i)=partSize i.1 := Nat.sub_add_cancel (size_pos i.1)
  have inj : Function.Injective f := by
    intro i j he
    have h2 : i.2=j.2 := congrArg (fun x : Fin N × Fin g => x.2) he
    refine Prod.ext ?_ h2
    have h : partSize i.1=partSize j.1 := by rw [← hf,← hf,he]
    apply Fin.ext
    unfold partSize at h
    split_ifs at h <;> omega
  have low (j : Fin N × Fin g) (hj : wt j ≤ s) : ∃ i, f i = j := by
    let i : Fin s := ⟨if wt j=s then 0 else wt j,by unfold wt at *; split <;> omega⟩
    have he : partSize i=wt j := by
      unfold i partSize
      have hp : 0<wt j := Nat.succ_pos _
      dsimp only
      split_ifs <;> omega
    refine ⟨(i,j.2),Prod.ext (Fin.ext ?_) rfl⟩
    simp [f,he,wt]
  let V := restricted (@wt g N) s 1 ∅
  have eq (x : Fin N × Fin g → ℕ) : x ∈ V ↔ Packets.mass wt x = s := by
    simp only [V,mem_restricted wt (fun _ => Nat.succ_pos _)]; simp
  have cap (x : ↥V) (j : Fin N × Fin g) : wt j*x.val j ≤ s :=
    (single_le_sum (s:=univ) (f:=fun i => wt i*x.val i) (fun _ _ => Nat.zero_le _)
      (mem_univ j)).trans_eq ((eq x.val).mp x.property)
  have zero (x : ↥V) (j : Fin N × Fin g) (hj : ¬∃ i, f i = j) : x.val j=0 := by
    apply Classical.byContradiction
    intro hnz
    exact hj (low j ((Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero hnz)).trans (cap x j)))
  have mass (x : Fin N × Fin g → ℕ) (h : ∀ j, (¬∃ i, f i=j) → x j=0) :
      Packets.mass wt x = ∑ i, partSize i.1*x (f i) := by
    have sub : (∑ j ∈ univ.image f, wt j*x j) = ∑ j, wt j*x j := by
      apply sum_subset (subset_univ _)
      intro j _ hj
      rw [h j (by simpa using hj),mul_zero]
    rw [Packets.mass,← sub,sum_image inj.injOn]
    simp only [hf]
  let raw (x : ↥V) : Colored g s := fun i => ⟨x.val (f i),Nat.lt_succ_of_le
    ((Nat.le_mul_of_pos_left _ (Nat.succ_pos _)).trans (cap x (f i)))⟩
  let enc (x : ↥V) : {p : Colored g s // partWeight p=s} :=
    ⟨raw x,(mass x.val (zero x)).symm.trans ((eq x.val).mp x.property)⟩
  have hi : Function.Injective enc := by
    intro x y he
    apply Subtype.ext
    funext j
    by_cases h : ∃ i, f i=j
    · obtain ⟨i,rfl⟩ := h
      exact congrArg Fin.val (congrFun (congrArg Subtype.val he) i)
    · rw [zero x j h,zero y j h]
  have onto : Function.Surjective enc := by
    intro p
    let x := Function.extend f (fun i => (p.val i).val) (fun _ => 0)
    have hx : x ∈ V := by
      rw [eq,mass x (fun j h => Function.extend_apply' _ _ _ h)]
      simp only [x,inj.extend_apply]
      exact p.property
    refine ⟨⟨x,hx⟩,Subtype.ext (funext fun i => Fin.ext ?_)⟩
    exact inj.extend_apply (fun j => (p.val j).val) (fun _ => 0) i
  have hh := Nat.card_congr (Equiv.ofBijective enc ⟨hi,onto⟩)
  rw [Nat.card_eq_fintype_card (α:=↥V),Fintype.card_coe] at hh
  exact congrArg (fun v : ℕ => (v:ℝ)) hh

theorem congr_delta {f h : ℕ → ℝ} {k s : ℕ}
    (eq : ∀ i, s ≤ i → i ≤ s+k → f i=h i) : delta f k s = delta h k s := by
  induction k generalizing s with
  | zero => exact eq s le_rfl le_rfl
  | succ k ih =>
    rw [delta,delta]
    exact congrArg₂ (· - ·) (ih fun i a b => eq i (by omega) (by omega))
      (ih fun i a b => eq i (by omega) (by omega))

theorem finite_bound {g k M s N : ℕ} (hg : 0<g) (hs : 2*k+1≤s)
    (room : s+k+M*(k*(2*k+1))≤N) :
    |delta (partitionPart g) k s| * ((M:ℝ)+1)^k ≤ 2^k * partitionPart g N := by
  let e : Fin N × Fin g := (⟨0,by omega⟩,⟨0,hg⟩)
  have types (j : ℕ) (hl : 2≤j) (hu : j≤2*k+1) : ∃ i : Fin N × Fin g, wt i=j :=
    ⟨(⟨j-1,by omega⟩,⟨0,hg⟩),Nat.sub_add_cancel (by omega)⟩
  have h := bound (w:=@wt g N) (e:=e) (fun _ => Nat.succ_pos _) rfl k M types ∅
    (by simp) s N (by omega) room
  have fd : delta (R (@wt g N) ∅) k s = delta (partitionPart g) k s :=
    congr_delta fun i _ hi => fixed (by omega)
  rw [fd,fixed le_rfl] at h
  exact h

end
end A002956.Differences
