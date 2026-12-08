import A002956.Basic

namespace A002956

def mass {n : ℕ} (v : Counts n) : ℕ := ∑ i, partSize i * v i

theorem size_pos {n : ℕ} (i : Fin n) : 0 < partSize i := by
  unfold partSize
  have := i.isLt
  split <;> omega

theorem mass_strict {n : ℕ} {u v : Counts n} (h : u ≤ v) (hne : u ≠ v) :
    mass u < mass v := by
  classical
  obtain ⟨j,hj⟩ : ∃ j, u j ≠ v j := by
    by_contra! hn
    exact hne (funext hn)
  exact Finset.sum_lt_sum (fun i _ => Nat.mul_le_mul_left _ (h i))
    ⟨j, Finset.mem_univ _, Nat.mul_lt_mul_of_pos_left (lt_of_le_of_ne (h j) hj) (size_pos j)⟩

theorem dvd_weight_iff_mass {n : ℕ} (v : Counts n) : n ∣ weight v ↔ n ∣ mass v := by
  suffices h : weight v ≡ mass v [MOD n] by
    simpa [Nat.modEq_zero_iff_dvd] using
      (show weight v ≡ 0 [MOD n] ↔ mass v ≡ 0 [MOD n] from
        ⟨(h.symm.trans ·), (h.trans ·)⟩)
  unfold weight mass
  have term (i : Fin n) : i.val * v i ≡ partSize i * v i [MOD n] := by
    apply Nat.ModEq.mul_right
    unfold partSize
    split
    · next e => simp [e, Nat.ModEq]
    · rfl
  generalize (Finset.univ : Finset (Fin n)) = s
  induction s using Finset.induction_on with
  | empty => simp [Nat.ModEq]
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (term i).add ih

def ordinaryCounts {n : ℕ} (p : Colored 1 n) : Counts n := fun i => (p (i,0)).val

theorem ordinary_mass {n : ℕ} (p : Colored 1 n) : mass (ordinaryCounts p) = partWeight p := by
  classical
  simp [mass, ordinaryCounts, partWeight, Fintype.sum_prod_type]

theorem partition_atom {n : ℕ} (hn : 0 < n) (p : Colored 1 n) (hp : partWeight p = n) :
    IsAtom (ordinaryCounts p) := by
  have hm := (ordinary_mass p).trans hp
  have z : mass (0 : Counts n) = 0 := by simp [mass]
  have hp0 : ordinaryCounts p ≠ 0 := by
    intro h
    rw [h, z] at hm
    omega
  refine ⟨hp0, (dvd_weight_iff_mass _).mpr (by rw [hm]), ?_⟩
  intro w hw hw0 hd
  by_contra hne
  have h₁ := mass_strict (u := (0 : Counts n)) (v := w) (fun _ => Nat.zero_le _) (Ne.symm hw0)
  rw [z] at h₁
  have h₂ := mass_strict hw hne
  have h₃ := Nat.le_of_dvd h₁ ((dvd_weight_iff_mass _).mp hd)
  omega

theorem partitions_one_le {n : ℕ} (hn : 0 < n) : partitions 1 n ≤ a n := by
  let f (p : {p : Colored 1 n // partWeight p = n}) : {v : Counts n // IsAtom v} :=
    ⟨ordinaryCounts p.val, partition_atom hn p.val p.property⟩
  apply Nat.card_le_card_of_injective f
  intro u v he
  apply Subtype.ext
  funext i
  obtain ⟨i,j⟩ := i
  have hj : j = 0 := Subsingleton.elim _ _
  subst j
  exact Fin.ext (congrFun (congrArg Subtype.val he) i)

end A002956
