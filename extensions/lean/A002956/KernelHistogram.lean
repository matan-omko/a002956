import A002956.KernelCount

namespace A002956.KernelCount
open Finset
noncomputable section
open scoped Classical
variable {g : ℕ}

def reach (v : Counts g) :=
  (univ.filter (fun t : Fin g => ∃ w ≤ v, weight w % g = t.val)).card

def hist (g r : ℕ) := Nat.card {v : {v : Counts g // ZeroFree v} // reach v.val = r}

theorem reach_le (v : Counts g) : reach v ≤ g := by
  unfold reach
  exact (card_filter_le _ _).trans (by simp)

theorem histogram_sum (g : ℕ) (_hg : 0<g) [Fintype {v : Counts g // ZeroFree v}] (f : ℕ → ℝ) :
    (∑ v : {v : Counts g // ZeroFree v}, f (reach v.val)) =
      ∑ r ∈ range (g+1), (hist g r : ℝ) * f r := by
  have h (v : {v : Counts g // ZeroFree v}) (_ : v ∈ univ) : reach v.val ∈ range (g+1) :=
    mem_range.mpr (Nat.lt_succ_of_le (reach_le _))
  rw [← sum_fiberwise_of_maps_to h]
  apply sum_congr rfl
  intro r _
  unfold hist
  rw [Nat.card_eq_fintype_card,Fintype.card_subtype,← nsmul_eq_mul,← sum_const]
  exact sum_congr rfl (fun i hi => congrArg f (mem_filter.mp hi).2)

theorem hist_outside {g t : ℕ} (ht : g<t) : hist g t = 0 := by
  haveI : IsEmpty {v : {v : Counts g // ZeroFree v} // reach v.val = t} :=
    ⟨fun v => (not_le.mpr ht) (v.property ▸ reach_le v.val.val)⟩
  unfold hist
  simp

def pop (g : ℕ) (B : ℕ → Bool) : ℕ → ℕ
  | 0 => 0
  | k+1 => pop g B k + if B (g-k) then 1 else 0

theorem pop_sum (g : ℕ) (B : ℕ → Bool) (k : ℕ) :
    pop g B k = ∑ j ∈ range k, if B (g-j) then 1 else 0 := by
  induction k with
  | zero => simp [pop]
  | succ k ih => rw [pop,ih,sum_range_succ]

theorem pop_reach {v : Counts g} {B : ℕ → Bool} (hb : ∀ i : ℕ, B i=true ↔ blocked v i) :
    pop g B g = reach v := by
  rw [pop_sum,← Fin.sum_univ_eq_sum_range (fun j => if B (g-j) then 1 else 0),
    reach,card_filter]
  apply sum_congr rfl
  intro i _
  have eq : B (g-i.val)=true ↔ ∃ w ≤ v, weight w % g = i.val := by
    rw [hb,blocked,Nat.cast_sub i.isLt.le,ZMod.natCast_self,zero_sub,neg_neg]
    simp only [ZMod.natCast_eq_natCast_iff,Nat.ModEq,Nat.mod_eq_of_lt i.isLt]
  simp only [eq]

abbrev Marked (v : Counts g) (r t : ℕ) := {w : Tail v r // reach (v+w.val)=t}

theorem split_marked (v : Counts g) (i : Fin g) (t : ℕ) :
    Nat.card (Marked v (i.val+1) t) =
      Nat.card (Marked v i.val t) + Nat.card (Marked (v+oneCopy i) (i.val+1) t) := by
  have hg : 0<g := lt_of_le_of_lt (Nat.zero_le _) i.isLt
  letI := finite_tail hg v i.val
  letI := finite_tail hg (v+oneCopy i) (i.val+1)
  let p : Tail v i.val ⊕ Tail (v+oneCopy i) (i.val+1) → Prop :=
    Sum.elim (fun w => reach (v+w.val)=t) (fun w => reach (v+oneCopy i+w.val)=t)
  let e := Equiv.ofBijective _ (split_tail v i)
  have he (x) : p x ↔ reach (v+(e x).val)=t := by
    cases x with
    | inl w => rfl
    | inr w =>
      change reach (v+oneCopy i+w.val)=t ↔ reach (v+(w.val+oneCopy i))=t
      rw [add_right_comm,add_assoc]
  rw [← Nat.card_sum]
  exact (Nat.card_congr ((Equiv.subtypeEquiv e he).symm.trans (Equiv.subtypeSum (p:=p))))

end
end A002956.KernelCount
