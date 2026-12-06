import A002956.ShapeSets

namespace A002956.Shape
open Finset
noncomputable section
variable {α G : Type*} [DecidableEq α] [AddCommGroup G] {w : α → ℤ} {t : α → G}
  {Y A : Finset α} {u : ℤ} {d m : ℕ} {z : G}

/-- A horizontal arithmetic progression of fixed color. Every step,
including the initial point, has a nonempty representation. -/
def Run (w : α → ℤ) (t : α → G) (A : Finset α) (u : ℤ) (z : G) (d m : ℕ) : Prop :=
  ∀ k : ℕ, k≤m → ∃ U ⊆ A, U.Nonempty ∧
    (∑ i ∈ U, w i)=u+(d:ℤ)*k ∧ (∑ i ∈ U, t i)=z

/-- One extra pair enlarges an existing run whenever the translates
overlap or touch. The displacement need not equal the original step. -/
theorem run_pair {i j : α} {r : ℕ} (p : Run w t A u z d m)
    (hi : i∉A) (hj : j∉A) (ht : t i=t j)
    (hw : w j=w i+(d:ℤ)*r) (hr : r≤m+1) :
    Run w t (insert i (insert j A)) (w i+u) (t i+z) d (m+r) := by
  intro k hk
  by_cases h : k≤m
  · obtain ⟨U,hu,_,ha,hb⟩ := p k h
    refine ⟨insert i U,insert_subset_insert i (hu.trans (subset_insert _ _)),insert_nonempty _ _,?_,?_⟩
    · rw [sum_insert (fun e => hi (hu e)),ha,add_assoc]
    · rw [sum_insert (fun e => hi (hu e)),hb]
  obtain ⟨U,hu,_,ha,hb⟩ := p (k-r) (by omega)
  refine ⟨insert j U,(insert_subset_insert j hu).trans (subset_insert _ _),insert_nonempty _ _,?_,?_⟩
  · rw [sum_insert (fun e => hj (hu e)),ha,hw,Nat.cast_sub (by omega)]
    ring
  · rw [sum_insert (fun e => hj (hu e)),hb,ht]

theorem seed_pair {i j : α} (ht : t i=t j) (hw : w j=w i+(d:ℤ)) :
    Run w t {i,j} (w i) (t i) d 1 := by
  intro k hk
  interval_cases k
  · exact ⟨{i},by simp,by simp,by simp,by simp⟩
  · exact ⟨{j},by simp,by simp,by simp [hw],by simp [ht]⟩

/-- Either there is a run from m disjoint equal-displacement pairs,
or fewer than 2m labels meet all pairs of this displacement. -/
theorem hit_or_run (w : α → ℤ) (t : α → G) (Y : Finset α) (d m : ℕ)
    (_hd : 0<d) (hm : 0<m) :
    (∃ A ⊆ Y, A.card≤2*m ∧ ∃ u z, Run w t A u z d m) ∨
    (∃ E : Finset α, E.card<2*m ∧
      ∀ i ∈ Y, ∀ j ∈ Y, t i=t j → w j=w i+(d:ℤ) → i∈E ∨ j∈E) := by
  induction m generalizing Y with
  | zero => omega
  | succ m ih =>
    by_cases h : ∃ i∈Y, ∃ j∈Y, t i=t j ∧ w j=w i+(d:ℤ)
    · obtain ⟨i,hi,j,hj,ht,hw⟩ := h
      by_cases hz : m=0
      · subst m
        exact Or.inl ⟨{i,j},insert_subset hi (singleton_subset_iff.mpr hj),by
          have := card_insert_le i ({j} : Finset α)
          simp only [card_singleton] at this; omega,_,_,seed_pair ht hw⟩
      let Z := (Y.erase i).erase j
      rcases ih Z (by omega) with ⟨A,ha,hs,u,z,p⟩|⟨E,he,hit⟩
      · have ii : i∉A := fun h => (mem_erase.mp (mem_erase.mp (ha h)).2).1 rfl
        have jj : j∉A := fun h => (mem_erase.mp (ha h)).1 rfl
        have ay : A⊆Y := ha.trans ((erase_subset _ _).trans (erase_subset _ _))
        refine Or.inl ⟨insert i (insert j A),insert_subset hi (insert_subset hj ay),?_,w i+u,t i+z,?_⟩
        · have := card_insert_le i (insert j A)
          have := card_insert_le j A
          omega
        · exact run_pair (r:=1) p ii jj ht (by simpa using hw) (by omega)
      · refine Or.inr ⟨insert i (insert j E),?_,?_⟩
        · have := card_insert_le i (insert j E)
          have := card_insert_le j E
          omega
        intro x hx y hy ht' hw'
        by_contra hno
        have hs := not_or.mp hno
        simp only [mem_insert,not_or] at hs
        exact (hit x (mem_erase.mpr ⟨hs.1.2.1,mem_erase.mpr ⟨hs.1.1,hx⟩⟩)
          y (mem_erase.mpr ⟨hs.2.2.1,mem_erase.mpr ⟨hs.2.1,hy⟩⟩) ht' hw').elim hs.1.2.2 hs.2.2.2
    · exact Or.inr ⟨∅,by simp,fun i hi j hj ht hw => (h ⟨i,hi,j,hj,ht,hw⟩).elim⟩

end
end A002956.Shape
