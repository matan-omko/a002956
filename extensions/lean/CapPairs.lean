import CapEndpoint
import PositiveCorrection
import A002956.HeightSharpKernel

namespace A002956.Correction
noncomputable section
open Finset PositiveStencil Shear ProfileRow
open scoped Classical
variable {g b : ℕ}

def holes (x : Pos g b) : Finset (Idx g b) := univ.filter fun i => (x i).val < b/(i.1.val+1)

theorem steps_card (x : Pos g b) : (steps x).length = (holes x).card := by
  unfold steps
  rw [List.length_map]
  have hh : ((List.finRange b).product (List.finRange g)).Nodup :=
    (List.nodup_finRange b).product (List.nodup_finRange g)
  rw [← List.toFinset_card_of_nodup (hh.filter (fun i => decide ((x i).val < b/(i.1.val+1))))]
  congr 1
  ext i
  rcases i with ⟨i,j⟩
  simp [holes,List.mem_product,List.mem_finRange]

private theorem missing_pair (x : Pos g b) {v : Balance.Ledger g b}
    (hv : Admissible (reach x) v) (i k : Idx g b)
    (hs : i.1.val+1 + (k.1.val+1) = b)
    (hc : (i.2.val:ZMod g) + k.2.val = -tagColor v) :
    i ∈ holes x ∨ k ∈ holes x := by
  by_contra! h
  simp [holes] at h
  have hi : 1 ≤ (x i).val :=
    le_trans ((Nat.le_div_iff_mul_le (by omega : 0 < i.1.val+1)).mpr (by omega)) h.1
  have hk : 1 ≤ (x k).val :=
    le_trans ((Nat.le_div_iff_mul_le (by omega : 0 < k.1.val+1)).mpr (by omega)) h.2
  have hn : v ≠ 0 := by
    intro he
    have hh := hv.1
    simp [he,tagMass] at hh
    omega
  apply hv.2 v le_rfl hn
  rw [hv.1]
  let a : Idx g b → ℕ := fun t => (if t=i then 1 else 0) + (if t=k then 1 else 0)
  refine ⟨le_rfl,a,?_,?_,?_⟩
  · intro t
    by_cases ht : t=i
    · subst t
      by_cases he : i=k
      · subst k
        have h2 : 2 ≤ (x i).val :=
          le_trans ((Nat.le_div_iff_mul_le (by omega : 0 < i.1.val+1)).mpr (by omega)) h.1
        simpa [a] using h2
      · simpa [a,he] using hi
    · by_cases he : t=k
      · subst t
        simpa [a,ht] using hk
      · simp [a,ht,he]
  · simpa [a,mul_add,Finset.sum_add_distrib,mul_ite] using hs
  · simpa [a,add_mul,Finset.sum_add_distrib,ite_mul] using hc

theorem ticket_steps (hg : 0 < g) (hb : 2 ≤ b) (t : Ticket g b) :
    g*b ≤ 4*(steps t.1).length := by
  letI : NeZero g := ⟨hg.ne'⟩
  let r := -tagColor t.2.val
  let f : Fin (b-1) × Fin g → Idx g b := fun i => (⟨i.1.val,by omega⟩,i.2)
  let k : Fin (b-1) × Fin g → Idx g b := fun i =>
    (⟨b-2-i.1.val,by omega⟩,⟨(r-(i.2.val:ZMod g)).val,ZMod.val_lt _⟩)
  have hf : Function.Injective f := by
    intro i j he
    exact Prod.ext (Fin.ext (congrArg (fun u => u.1.val) he)) (congrArg (fun u : Idx g b => u.2) he)
  have hk : Function.Injective k := by
    intro i j he
    have ha : b-2-i.1.val = b-2-j.1.val := congrArg (fun u => u.1.val) he
    have hc : r-(i.2.val:ZMod g) = r-(j.2.val:ZMod g) := by
      simpa [k] using congrArg (fun u => (u.2.val:ZMod g)) he
    refine Prod.ext (Fin.ext (by omega)) (Fin.ext ?_)
    simpa [ZMod.val_natCast_of_lt i.2.isLt,ZMod.val_natCast_of_lt j.2.isLt] using
      congrArg ZMod.val (sub_right_injective hc)
  let S := holes t.1
  have count (u : Fin (b-1) × Fin g → Idx g b) (hu : Function.Injective u) :
      (univ.filter (fun i => u i ∈ S)).card ≤ S.card :=
    card_le_card_of_injOn u (fun _ h => (mem_filter.mp h).2) hu.injOn
  have h : univ ⊆ (univ.filter fun i => f i ∈ S) ∪ (univ.filter fun i => k i ∈ S) := by
    intro i _
    simp only [mem_union,mem_filter,mem_univ,true_and]
    apply missing_pair _ t.2.property
    · dsimp [f,k]; omega
    · simp [f,k,r]
  have hc := (card_le_card h).trans ((card_union_le _ _).trans
    (Nat.add_le_add (count f hf) (count k hk)))
  simp only [card_univ,Fintype.card_prod,Fintype.card_fin] at hc
  rw [steps_card,mul_comm g]
  have hz := Nat.mul_le_mul_right g (show b ≤ 2*(b-1) by omega)
  rw [mul_assoc] at hz
  unfold S at hc
  omega

end
end A002956.Correction
