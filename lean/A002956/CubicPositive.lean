import A002956.CubicBand

namespace A002956.Cubic
open Finset
open scoped Classical

variable {b m s t : ℕ} {x : Pos b}

private def mass (a : Fin b → ℕ) := ∑ i, (i.val+1)*a i

private theorem mass_add (a c : Fin b → ℕ) : mass (a+c) = mass a + mass c := by
  simp [mass, mul_add, sum_add_distrib]

private theorem mass_single (i : Fin b) : mass (Pi.single i 1) = i.val+1 := by
  simp [mass, Pi.single_apply]

/-- Nonzero total residue forces at least one part of nonzero residue. -/
private theorem pick (a : Fin b → ℕ) (ha : mass a % 3 ≠ 0) :
    ∃ (i : Fin b) (c : Fin b → ℕ), (i.val+1)%3 ≠ 0 ∧ a = Pi.single i 1 + c := by
  have hp : ∃ i : Fin b, (i.val+1)%3 ≠ 0 ∧ 0 < a i := by
    by_contra! h
    apply ha
    apply Nat.mod_eq_zero_of_dvd
    apply Finset.dvd_sum
    intro i _
    by_cases hi : (i.val+1)%3=0
    · exact dvd_mul_of_dvd_left (Nat.dvd_of_mod_eq_zero hi) _
    simp [Nat.eq_zero_of_le_zero (h i hi)]
  obtain ⟨i,hi,hp⟩ := hp
  refine ⟨i,a-Pi.single i 1,hi,?_⟩
  funext j
  by_cases hj : j=i
  · subst j
    simp
    omega
  simp [Pi.single_eq_of_ne hj]

/-- Any positive subset using only nonmultiples of three can be
completed to the desired mass by one available multiple of three. -/
private theorem fill (hc : ∀ i : Fin b, (i.val+1)%3=0 → (x i).val=b/(i.val+1))
    {n : ℕ} (hn : n ≤ b) {a : Fin b → ℕ}
    (ha : ∀ i, a i ≤ (x i).val) (hz : ∀ i : Fin b, (i.val+1)%3=0 → a i=0)
    (hl : mass a ≤ n) (hr : mass a % 3 = n%3) : reach x n 0 := by
  refine ⟨hn,?_⟩
  by_cases he : mass a=n
  · exact ⟨a,ha,he⟩
  let j : Fin b := ⟨n-mass a-1,by omega⟩
  have hj : j.val+1=n-mass a := by dsimp [j]; omega
  have h3 : (j.val+1)%3=0 := by omega
  refine ⟨a+Pi.single j 1,?_,?_⟩
  · intro i
    by_cases hi : i=j
    · subst i
      simp only [Pi.add_apply,Pi.single_eq_same,hz j h3,hc j h3,zero_add]
      exact (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
    simpa [Pi.single_eq_of_ne hi] using ha i
  change mass _ = _
  rw [mass_add,mass_single]
  omega

private theorem forbid (hc : ∀ i : Fin b, (i.val+1)%3=0 → (x i).val=b/(i.val+1))
    {n : ℕ} (hn : n ≤ b) (h : ¬ reach x n 0) (i : Fin b)
    (hi : (i.val+1)%3 ≠ 0) (hl : i.val+1≤n) (hr : (i.val+1)%3=n%3) : (x i).val=0 := by
  by_contra! hp
  apply h
  apply fill hc hn (a:=Pi.single i 1)
  · intro j
    by_cases hj : j=i
    · subst j; simp; omega
    simp [Pi.single_eq_of_ne hj]
  · intro j hj
    exact Pi.single_eq_of_ne (by rintro rfl; contradiction) _
  · rwa [mass_single]
  · rwa [mass_single]

private theorem no_pair (hs : s=1 ∨ s=2) (hb : b=3*m+2*s)
    (hc : ∀ i : Fin b, (i.val+1)%3=0 → (x i).val=b/(i.val+1)) (h : ¬ reach x b 0)
    (i j : Fin b) (hi : (i.val+1)%3=s) (hj : (j.val+1)%3=s)
    (hl : i.val+1+(j.val+1)≤b) (hp : 0<(x i).val) :
    (x j).val = if j.val+1=i.val+1 then 1 else 0 := by
  by_contra bad
  apply h
  apply fill hc le_rfl (a:=Pi.single i 1 + Pi.single j 1)
  · intro k
    by_cases hi' : k=i
    · subst k
      by_cases hj' : i=j
      · subst j; simp at bad ⊢; omega
      simp [Pi.single_eq_of_ne hj']; omega
    by_cases hj' : k=j
    · subst k
      have hne : j.val+1 ≠ i.val+1 := by omega
      rw [if_neg hne] at bad
      simp [Pi.single_eq_of_ne hi']
      omega
    simp [Pi.single_eq_of_ne hi',Pi.single_eq_of_ne hj']
  · intro k hk
    have hi' : k≠i := by rintro rfl; omega
    have hj' : k≠j := by rintro rfl; omega
    simp [Pi.single_eq_of_ne hi',Pi.single_eq_of_ne hj']
  · rwa [mass_add,mass_single,mass_single]
  · rw [mass_add,mass_single,mass_single]; omega

/-- In the absence of the opposite residue, a hit on the total
must use two parts of residue s, possibly two copies of one part. -/
private theorem pair_of_reach (hs : s=1 ∨ s=2) (hb : b=3*m+2*s)
    (hban : ∀ i : Fin b, (i.val+1)%3=3-s → (x i).val=0) (h : reach x b 0) :
    ∃ i j : Fin b, (i.val+1)%3=s ∧ (j.val+1)%3=s ∧
      i.val+1+(j.val+1)≤b ∧ 0<(x i).val ∧ 0<(x j).val ∧ (i=j → 2≤(x i).val) := by
  obtain ⟨_,a,ha,he⟩ := h
  change mass a=b at he
  obtain ⟨i,c,hi,rfl⟩ := pick a (by omega)
  rw [mass_add,mass_single] at he
  have hp := ha i
  simp only [Pi.add_apply,Pi.single_eq_same] at hp
  have his : (i.val+1)%3=s := by
    by_contra hn
    have := hban i (by omega)
    omega
  obtain ⟨j,d,hj,rfl⟩ := pick c (by omega)
  rw [mass_add,mass_single] at he
  have hq := ha j
  simp only [Pi.add_apply,Pi.single_eq_same] at hq
  have hjs : (j.val+1)%3=s := by
    by_contra hn
    have := hban j (by omega)
    omega
  refine ⟨i,j,his,hjs,by omega,by omega,by omega,?_⟩
  rintro rfl
  simp only [Pi.add_apply,Pi.single_eq_same] at hp
  omega

private theorem safe_band (hs : s=1 ∨ s=2) (hb : b=3*m+2*s) {d : ℕ}
    (ht : m/2 ≤ t) (hd : d=0 ∨ d=3*(m-t)+s) (h : band s t d x) :
    ¬ reach x b 0 := by
  intro hr
  have hban (i : Fin b) (hi : (i.val+1)%3=3-s) : (x i).val=0 := by
    rw [h i (.inl hi),if_neg (by omega)]
  obtain ⟨i,j,hi,hj,hl,hu,hv,hdbl⟩ := pair_of_reach hs hb hban hr
  have hh (u : Fin b) (hsu : (u.val+1)%3=s) (hp : 0<(x u).val)
      (hl : u.val+1 ≤ 3*t+s) : u.val+1=d ∧ (x u).val=1 := by
    have he := h u (.inr ⟨hsu,hl⟩)
    split at he <;> omega
  have hor : i.val+1≤3*t+s ∨ j.val+1≤3*t+s := by omega
  have hii : i.val+1≤3*t+s := hor.elim id fun hj' => by
    have := hh j hj hv hj'
    omega
  obtain ⟨hdi,hxi⟩ := hh i hi hu hii
  obtain ⟨hdj,_⟩ := hh j hj hv (by omega)
  have he := hdbl (by omega)
  omega

theorem single_split (hs : s=1 ∨ s=2) (hb : b=3*m+2*s)
    (hc : ∀ i : Fin b, (i.val+1)%3=0 → (x i).val=b/(i.val+1)) :
    ¬ reach x b 0 ↔ band s (m/2) 0 x ∨
      ∃ k ∈ range (m/2+1), band s (m-k) (3*k+s) x := by
  constructor
  · intro h
    have hban (j : Fin b) (hj : (j.val+1)%3=3-s) : (x j).val=0 :=
      forbid hc le_rfl h j (by omega) j.isLt (by omega)
    by_cases he : ∃ i : Fin b, (i.val+1)%3=s ∧ i.val+1≤3*(m/2)+s ∧ 0<(x i).val
    · obtain ⟨i,hi,hl,hp⟩ := he
      let k := (i.val+1)/3
      have hk : i.val+1=3*k+s := by unfold k; omega
      refine .inr ⟨k,mem_range.mpr (by omega),?_⟩
      intro j hj
      rcases hj with hj|⟨hj,hj'⟩
      · rw [hban j hj,if_neg (by omega)]
      rw [←hk]
      exact no_pair hs hb hc h i j hi hj (by omega) hp
    · push_neg at he
      left
      intro i hi
      rw [if_neg (by omega)]
      rcases hi with hi|⟨hi,hl⟩
      · exact hban i hi
      exact Nat.eq_zero_of_le_zero (he i hi hl)
  · rintro (h|⟨k,hk,h⟩)
    · exact safe_band hs hb le_rfl (.inl rfl) h
    · rw [mem_range] at hk
      exact safe_band hs hb (by omega) (.inr (by omega)) h

theorem double_iff (hs : s=1 ∨ s=2) (hb : b=3*m+2*s)
    (hc : ∀ i : Fin b, (i.val+1)%3=0 → (x i).val=b/(i.val+1))
    {k : ℕ} (hk : k∈range (m/2+1)) :
    (¬ reach x b 0 ∧ ¬ reach x (3*k+s) 0 ∧ ¬ reach x (3*(m-k)+s) 0) ↔
      band s (m-k) 0 x := by
  rw [mem_range] at hk
  constructor
  · rintro ⟨h,_,hl⟩ i hi
    rw [if_neg (by omega)]
    rcases hi with hi|⟨hi,hu⟩
    · exact forbid hc le_rfl h i (by omega) i.isLt (by omega)
    exact forbid hc (by omega) hl i (by omega) hu (by omega)
  · intro h
    have small (n : ℕ) (hn : n ≤ 3*(m-k)+s) (hn' : n%3=s) : ¬ reach x n 0 := by
      rintro ⟨_,a,ha,he⟩
      change mass a=n at he
      obtain ⟨i,c,hi,rfl⟩ := pick a (by omega)
      rw [mass_add,mass_single] at he
      have hp := ha i
      simp only [Pi.add_apply,Pi.single_eq_same] at hp
      rw [h i (by omega),if_neg (by omega)] at hp
      omega
    exact ⟨safe_band hs hb (by omega) (.inl rfl) h,
      small _ (by omega) (by omega), small _ le_rfl (by omega)⟩

end A002956.Cubic
