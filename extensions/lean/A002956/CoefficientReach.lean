import A002956.CoefficientTransfer

namespace A002956.Transfer
open Finset LiftedParts
noncomputable section
variable {α : Type} [Fintype α] [DecidableEq α] {g q : ℕ}

def color (C : α → ZMod g) (v : α → ℕ) := ∑ i, (v i:ZMod g)*C i

def reaches (b : ℕ) (w : α → ℕ) (C : α → ZMod g) (v : α → ℕ) (m : ℕ) (r : ZMod g) :=
  m≤b ∧ ∃ u≤v, Packets.mass w u=m ∧ color C u=r

theorem color_add (C : α → ZMod g) (v : α → ℕ) (i : α) :
    color C (v + Pi.single i 1) = color C v + C i := by
  simp [color,add_mul,sum_add_distrib,Pi.single_apply,ite_mul,sum_ite_eq']

theorem one_reach (b : ℕ) (w : α → ℕ) (C : α → ZMod g) (v : α → ℕ) (i : α) :
    addPair b (w i) (C i) (reaches b w C v) = reaches b w C (v + Pi.single i 1) := by
  funext m r
  apply propext
  constructor
  · rintro (⟨hm,u,hu,hw,hc⟩|⟨hm,hi,_,u,hu,hw,hc⟩)
    · exact ⟨hm,u,hu.trans le_self_add,hw,hc⟩
    · refine ⟨hm,u+Pi.single i 1,add_le_add_right hu _,?_,?_⟩
      · rw [Differences.mass_add,hw,Nat.sub_add_cancel hi]
      · rw [color_add,hc,sub_add_cancel]
  · rintro ⟨hm,u,hu,hw,hc⟩
    by_cases h : u≤v
    · exact Or.inl ⟨hm,u,h,hw,hc⟩
    have hi : ¬u i≤v i := by
      intro ha
      apply h
      intro j
      by_cases he : j=i
      · subst j; exact ha
      · simpa [Pi.single_eq_of_ne he] using hu j
    let z := u-Pi.single i (1:ℕ)
    have he : z+Pi.single i 1=u := by
      funext j
      by_cases hj : j=i
      · subst j; simp [z]; omega
      · simp [z,Pi.single_eq_of_ne hj]
    rw [← he,Differences.mass_add] at hw
    rw [← he,color_add] at hc
    rw [← he] at hu
    exact Or.inr ⟨hm,by omega,by omega,z,le_of_add_le_add_right hu,by omega,
      eq_sub_of_add_eq hc⟩

theorem many_reach (b : ℕ) (w : α → ℕ) (C : α → ZMod g) (v : α → ℕ) (i : α) (k : ℕ) :
    (addPair b (w i) (C i))^[k] (reaches b w C v)=reaches b w C (v+Pi.single i k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply',ih,one_reach,add_assoc,← Pi.single_add]

def insertAll (v : α → ℕ) (L : List α) := ∑ i ∈ L.toFinset, Pi.single i (v i)

theorem run_reach (b : ℕ) (w : α → ℕ) (C : α → ZMod g) (v z : α → ℕ)
    (L : List α) (hn : L.Nodup) :
    run (fun i => addPair b (w i) (C i)) L v (reaches b w C z) =
      reaches b w C (z+insertAll v L) := by
  induction L generalizing z with
  | nil => simp [run,insertAll]
  | cons i L ih =>
    obtain ⟨hi,hL⟩ := List.nodup_cons.mp hn
    rw [run,many_reach,ih _ hL,add_assoc]
    simp only [insertAll,List.toFinset_cons,sum_insert (show i∉L.toFinset by simpa using hi)]

theorem reach_small (b : ℕ) (w : α → ℕ) (C : α → ZMod g) (v : α → ℕ)
    (L : List α) (active : ∀ i, w i≤b → i∈L) :
    reaches b w C (insertAll v L) = reaches b w C v := by
  have at_i (i : α) : insertAll v L i = if i ∈ L.toFinset then v i else 0 := by
    simp [insertAll,sum_apply,Pi.single_apply,sum_ite_eq']
  funext m r
  apply propext
  constructor
  · rintro ⟨hm,u,hu,hw,hc⟩
    refine ⟨hm,u,hu.trans ?_,hw,hc⟩
    intro i
    change insertAll v L i ≤ v i
    rw [at_i]
    split
    · exact le_rfl
    · exact Nat.zero_le _
  · rintro ⟨hm,u,hu,hw,hc⟩
    refine ⟨hm,u,?_,hw,hc⟩
    intro i
    change u i ≤ insertAll v L i
    rw [at_i]
    split
    · exact hu i
    · next he =>
      apply Nat.le_of_not_gt; intro hi
      have h := (single_le_sum (s:=univ) (fun j _ => Nat.zero_le (w j*u j))
        (mem_univ i)).trans_eq hw
      exact he (List.mem_toFinset.mpr (active i ((Nat.le_mul_of_pos_right _ hi).trans (h.trans hm))))

theorem reachable_transfer (hq : 0<q) (b : ℕ) (C : Fin (g*q) → ZMod g)
    (score : (ℕ → ZMod g → Prop) → ℝ) (L : List (Fin (g*q))) (hn : L.Nodup)
    (active : ∀ i, size q i≤b → i∈L) :
    (∑ v ∈ level (size q) q, score (reaches b (size q) C v)) =
      evaluate (size q) (fun i => b / size q i) (fun i => addPair b (size q i) (C i))
        score (partitionPart g) L (reaches b (size q) C 0) q := by
  rw [← colored_transfer hq b C score L hn]
  apply sum_congr rfl
  intro v _
  rw [run_reach b (size q) C v 0 L hn,zero_add,reach_small b (size q) C v L active]

end
end A002956.Transfer
