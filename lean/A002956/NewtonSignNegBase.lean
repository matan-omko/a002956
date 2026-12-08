import A002956.NewtonSignDefs

namespace A002956.Cubic
open Finset Balance ProfileRow ProfileRow.LedgerEval
noncomputable section
variable {b m s : ℕ}

private theorem reach_mult (x : Pos b)
    (hc : ∀ i : Fin b, (i.val+1)%3=0 → (x i).val=b/(i.val+1))
    (k : ℕ) (hk : k≤b) (he : k%3=0) : reach x k 0 := by
  by_cases hz : k=0
  · exact ⟨hk,0,fun _ => Nat.zero_le _,by simp [hz]⟩
  let i : Fin b := ⟨k-1,by omega⟩
  have hi : i.val+1=k := by simp [i]; omega
  refine ⟨hk,Pi.single i 1,?_,?_⟩
  · intro j
    by_cases h : j=i
    · subst j
      rw [Pi.single_eq_same,hc i (hi ▸ he),hi]
      exact Nat.div_pos hk (by omega)
    · simp [Pi.single_eq_of_ne h]
  · simp [Pi.single_apply,mul_ite,sum_ite_eq',hi]

theorem ledger_zero {b : ℕ} (x : Pos b) (hb : 0 < b) (hd : b%3=0)
    (hc : ∀ i : Fin b, (i.val+1)%3=0 → (x i).val=b/(i.val+1)) :
    Nat.card {v : Ledger 1 b // Admissible (reach x) v} = 0 := by
  haveI : IsEmpty {v : Ledger 1 b // Admissible (reach x) v} := ⟨by
    rintro ⟨v,hm,hs⟩
    have hv : v≠0 := by rintro rfl; simp [tagMass] at hm; omega
    exact hs v le_rfl hv (by rw [hm]; exact reach_mult x hc b le_rfl hd)⟩
  simp

abbrev NegVec (b : ℕ) := Vec 1 b
def idx (b a : ℕ) : Slot 1 b := (⟨min a b,by omega⟩,0)
def cell (b a : ℕ) : NegVec b := Pi.single (idx b a) 1
def duo (b m s j : ℕ) : NegVec b := cell b (3*j+s) + cell b (3*(m-j)+s)

theorem cell_mass {a : ℕ} (ha : a≤b) : LedgerEval.mass (cell b a) = a := by
  simp [cell,LedgerEval.mass,Packets.mass,Pi.single_apply,mul_ite,sum_ite_eq',LedgerEval.wt,idx,ha]

theorem cell_ne (b a : ℕ) : cell b a ≠ 0 := by
  intro h
  have := congrFun h (idx b a)
  simp [cell] at this

theorem mass_join (u v : NegVec b) : LedgerEval.mass (u+v) = LedgerEval.mass u + LedgerEval.mass v := by
  simp [LedgerEval.mass,Packets.mass,mul_add,sum_add_distrib]

private theorem take_one (v : NegVec b) (hv : v≠0) :
    ∃ (a : ℕ) (u : NegVec b), a≤b ∧ v = u+cell b a := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hv
  have he : idx b i.1.val=i := Prod.ext (Fin.ext (min_eq_left (by omega))) (Subsingleton.elim _ _)
  refine ⟨i.1.val,v-cell b i.1.val,by omega,?_⟩
  symm
  funext j
  simp only [Pi.add_apply,Pi.sub_apply]
  apply Nat.sub_add_cancel
  by_cases h : j=i
  · subst j
    rw [cell,he,Pi.single_eq_same]
    exact Nat.one_le_iff_ne_zero.mpr hi
  rw [cell,he,Pi.single_eq_of_ne h]
  exact Nat.zero_le _

theorem neg_shape (x : Pos b) (hs : s=1 ∨ s=2) (hb : b=3*m+2*s)
    (hc : ∀ i : Fin b, (i.val+1)%3=0 → (x i).val=b/(i.val+1))
    (v : NegVec b) (hv : safe (reach x) v) (hm : LedgerEval.mass v=b) :
    v=cell b b ∨ ∃ j ∈ range (m/2+1), duo b m s j = v := by
  have hn (u : NegVec b) (hu : u ≤ v) (hn : u≠0) : LedgerEval.mass u % 3 ≠ 0 := by
    intro he
    have hle : LedgerEval.mass u ≤ b := (sum_le_sum (fun i _ => Nat.mul_le_mul_left (LedgerEval.wt i)
      (hu i))).trans_eq hm
    exact hv _ hu hn (reach_mult x hc _ hle he)
  have h0 : v≠0 := by rintro rfl; simp [LedgerEval.mass,Packets.mass] at hm; omega
  obtain ⟨a,u,ha,rfl⟩ := take_one v h0
  rw [mass_join,cell_mass ha] at hm
  by_cases hu : u=0
  · subst u
    simp [LedgerEval.mass,Packets.mass] at hm
    left
    rw [zero_add,hm]
  right
  obtain ⟨c,w,hc',rfl⟩ := take_one u hu
  rw [mass_join,cell_mass hc'] at hm
  have h₁ := hn (cell b a) le_add_self (cell_ne _ _)
  have h₂ := hn (cell b c) (le_add_self.trans le_self_add) (cell_ne _ _)
  rw [cell_mass ha] at h₁
  rw [cell_mass hc'] at h₂
  have hw : w=0 := by
    by_contra hw
    have h₃ := hn w (le_self_add.trans le_self_add) hw
    have h₄ := hn (w+cell b c) le_self_add hu
    have h₅ := hn (w+cell b a) (by rw [add_right_comm w (cell b c)]; exact le_self_add)
      (fun h => hw (le_antisymm (le_self_add.trans_eq h) (fun _ => Nat.zero_le _)))
    have h₆ := hn (cell b c+cell b a) (by rw [add_assoc]; exact le_add_self)
      (fun h => cell_ne b c (le_antisymm (le_self_add.trans_eq h) (fun _ => Nat.zero_le _)))
    rw [mass_join,cell_mass hc'] at h₄
    rw [mass_join,cell_mass ha] at h₅
    rw [mass_join,cell_mass ha,cell_mass hc'] at h₆
    omega
  subst w
  rw [zero_add]
  have hz : LedgerEval.mass (0 : NegVec b) = 0 := by simp [LedgerEval.mass,Packets.mass]
  rw [hz] at hm
  by_cases h : c≤a
  · refine ⟨c/3,mem_range.mpr (by omega),?_⟩
    rw [duo,show 3*(c/3)+s=c by omega,show 3*(m-c/3)+s=a by omega]
  · refine ⟨a/3,mem_range.mpr (by omega),?_⟩
    rw [duo,show 3*(a/3)+s=a by omega,show 3*(m-a/3)+s=c by omega,add_comm]

end
end A002956.Cubic
