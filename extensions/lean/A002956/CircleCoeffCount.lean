import A002956.Basic

namespace A002956.Circle
open Finset
noncomputable section

abbrev Box (g N K : ℕ) := Fin N × Fin g → Fin (K+1)

variable {g m N K : ℕ}

def boxMass (v : Box g N K) : ℕ := ∑ i, (i.1.val+1) * (v i).val

def placePart (h : m≤N) (i : Fin m × Fin g) : Fin N × Fin g :=
  (⟨partSize i.1 - 1,by unfold partSize; split <;> omega⟩,i.2)

theorem place_weight (h : m≤N) (i : Fin m × Fin g) :
    (placePart h i).1.val+1 = partSize i.1 := by
  dsimp only [placePart]
  unfold partSize
  split <;> omega

theorem place_inj (h : m≤N) : Function.Injective (placePart (g:=g) h) := by
  intro i j he
  have hs : partSize i.1=partSize j.1 := by rw [← place_weight h i,he,place_weight]
  have hsnd := congrArg Prod.snd he
  refine Prod.ext (Fin.ext ?_) hsnd
  unfold partSize at hs
  split_ifs at hs <;> omega

theorem box_count (g m N K : ℕ) (hn : m≤N) (hk : m≤K) :
    Nat.card {v : Box g N K // boxMass v = m} = partitions g m := by
  let f := placePart (g:=g) hn
  have inj : Function.Injective f := place_inj hn
  have sm (v : Box g N K) (hv : ∀ i, (∀ j, f j≠i) → (v i).val=0) :
      boxMass v = ∑ j, partSize j.1 * (v (f j)).val := by
    have he : (∑ i ∈ univ.image f, (i.1.val+1) * (v i).val) = boxMass v := by
      apply sum_subset (subset_univ _)
      intro i _ hi
      rw [hv i (by simpa [mem_image] using hi),mul_zero]
    rw [← he,sum_image inj.injOn]
    simp only [f,place_weight]
  let Full := {v : Box g N K // boxMass v = m}
  have bound (v : Full) (i : Fin N × Fin g) : (i.1.val+1)*(v.val i).val≤m :=
    (single_le_sum (s:=univ) (fun j => fun _ => Nat.zero_le ((j.1.val+1) * (v.val j).val))
      (mem_univ i)).trans_eq v.property
  have miss (v : Full) (i : Fin N × Fin g) (notin : ∀ j, f j≠i) : (v.val i).val=0 := by
    by_contra hz
    have he := (Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero hz)).trans (bound v i)
    let j : Fin m := ⟨if i.1.val+1=m then 0 else i.1.val+1,by split <;> omega⟩
    apply notin (j,i.2)
    refine Prod.ext (Fin.ext ?_) rfl
    apply Nat.succ.inj
    change (placePart hn (j,i.2)).1.val+1 = i.1.val+1
    rw [place_weight]
    by_cases hh : i.1.val+1 = m
    · simp [partSize,j,hh]
    · simp [partSize,j,hh]
  let pull (v : Full) : Colored g m := fun j =>
    ⟨(v.val (f j)).val,Nat.lt_succ_of_le ((Nat.le_mul_of_pos_left _
      (Nat.succ_pos _)).trans (bound v (f j)))⟩
  let p (v : Full) : {w : Colored g m // partWeight w=m} :=
    ⟨pull v,(sm v.val (miss v)).symm.trans v.property⟩
  have bij : Function.Bijective p := by
    constructor
    · intro x y e
      apply Subtype.ext
      funext i
      apply Fin.ext
      by_cases hi : ∃ j, f j=i
      · obtain ⟨j,rfl⟩ := hi
        exact congrArg (fun w : {w : Colored g m // partWeight w=m} => (w.val j).val) e
      · rw [miss x i (by simpa using hi),miss y i (by simpa using hi)]
    · intro w
      let v : Box g N K := Function.extend f
        (fun j => Fin.castLE (Nat.succ_le_succ hk) (w.val j)) (fun _ => 0)
      have hv (j) : (v (f j)).val=(w.val j).val := by
        unfold v
        rw [inj.extend_apply]
        rfl
      have off (i) (hi : ∀ j, f j≠i) : (v i).val=0 := by
        unfold v
        rw [Function.extend_apply' _ _ _ (by simpa using hi : ¬∃ j, f j=i)]
        rfl
      have h : boxMass v=m := by
        rw [sm v off]
        simp only [hv]
        exact w.property
      exact ⟨⟨v,h⟩,Subtype.ext (funext fun j => Fin.ext (hv j))⟩
  exact Nat.card_congr (Equiv.ofBijective p bij)

end
end A002956.Circle
