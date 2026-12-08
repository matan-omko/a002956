import SparseAccuracy
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Max

/-! # The exact common error at a given budget -/

namespace Minimax.Sparse
open Finset
open scoped Classical
noncomputable section

variable (D : Dictionary) {R : Levels}

/-- Largest requested jump at a threshold, with missing contributions set to zero. -/
def jump (R : Levels) (z : ℕ × ℕ) : ℝ :=
  let w := fun k => D.w (z.1^k) (z.1^k)
  max (if z ∈ R then w z.2 else 0)
    (if (z.1,z.2-1) ∈ R then w (z.2-1) - D.w (z.1^(z.2-1)) 0 else 0)

theorem mem_marks_iff (hR : Valid R) {r : ℝ} (hr : 0 ≤ r) (z : ℕ × ℕ) :
    z ∈ marks D R (fun _ _ => r) ↔ 2*r < jump D R z := by
  obtain ⟨p,_|e⟩ := z
  · have h : (p,0) ∉ R := fun hz => (Nat.lt_irrefl _) (hR p 0 hz).2
    simp [marks,jump,h,hr]
  simp only [marks,jump,mem_union,mem_image,mem_filter,Prod.exists,Prod.mk.injEq,
    Nat.succ.injEq,Nat.add_sub_cancel,exists_eq_right_right,exists_eq_right,lt_max_iff]
  split_ifs <;> simp_all [not_lt.mpr hr]

/-- Half the largest minimum jump among all separated (b+1)-sets, or zero if none. -/
def bottleneck (R : Levels) (b : ℕ) : ℝ :=
  let packs := ((levels R).powersetCard (b+1)).filter Packed
  (insert 0 (packs.image fun P =>
    if h : P.Nonempty then P.inf' h (fun z => jump D R z / 2) else 0)).max'
    (insert_nonempty _ _)

theorem bottleneck_iff (hR : Valid R) (b : ℕ) {r : ℝ} :
    bottleneck D R b ≤ r ↔ 0 ≤ r ∧
      ∃ V : Finset ℕ, 0 ∉ V ∧ V.card ≤ b ∧ Accurate D R (fun _ _ => r) V := by
  simp only [bottleneck,max'_le_iff,forall_mem_insert,forall_mem_image,mem_filter,
    mem_powersetCard]
  refine and_congr_right fun hr => ?_
  rw [budget_iff D hR (ε:=fun _ _ => r) (fun _ _ _ => hr)]
  let M := marks D R (fun _ _ => r)
  have sub : M ⊆ levels R :=
    union_subset_union (filter_subset _ _) (image_mono _ (filter_subset _ _))
  have ht : Valid M := marks_valid D hR _
  have equiv (P : Levels) (hp : P.card = b+1) :
      r < (if h : P.Nonempty then P.inf' h (fun z => jump D R z / 2) else 0) ↔ P ⊆ M := by
    rw [dif_pos (card_pos.mp (by omega : 0 < P.card)),lt_inf'_iff]
    simp only [M,Finset.subset_iff,mem_marks_iff D hR hr,lt_div_iff₀' (by norm_num : (0:ℝ)<2)]
  constructor
  · intro h
    by_contra! hc
    obtain ⟨P,hP,hs⟩ := exists_subset_card_eq (show b+1 ≤ (greedy M).card from hc)
    have hp : Packed P := fun p e ha hb => packed M p e (hP ha) (hP hb)
    have hm := hP.trans (greedy_sub M)
    exact (not_lt.mpr (h ⟨⟨hm.trans sub,hs⟩,hp⟩)) ((equiv P hs).mpr hm)
  · rintro hc P ⟨⟨_,hs⟩,hp⟩
    apply le_of_not_gt
    intro he
    have := ((minmax D ht).2.2.2.2 ⟨P,(equiv P hs).mp he,hp,rfl⟩).trans hc
    omega

theorem budget_radius (hR : Valid R) (b : ℕ) :
    IsLeast {r | 0 ≤ r ∧ ∃ V : Finset ℕ, 0 ∉ V ∧ V.card ≤ b ∧ Accurate D R (fun _ _ => r) V}
      (bottleneck D R b) :=
  ⟨(bottleneck_iff D hR b).mp le_rfl, fun _ h => (bottleneck_iff D hR b).mpr h⟩

end
end Minimax.Sparse
