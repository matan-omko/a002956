import FiniteTail
import Mathlib.Order.Interval.Finset.Nat

/-! # Finite excursions from a recurrent profile

Every gap is either a recurrent gap, a gap between exceptional values or
a gap between an exceptional value and a recurrent value on its fiber.
There is no need to enumerate a period when the recurrent ranges are known.
-/
namespace Joint
noncomputable section

variable {α : Type*} {W : ℕ → α} {z f c : ℕ → ℝ}
  {N T : ℕ} {B r : ℝ}

theorem radius_le_iff (hz : ∀ n, N ≤ n → |z n| ≤ B) :
    radius W z N ≤ r ↔ ∀ n m, N ≤ n → N ≤ m → W n = W m → |z n - z m| ≤ 2*r := by
  have hm := minimax (W := W) hz
  constructor
  · intro h n m hn hm' he
    have hg := fits_iff.mp hm.1
    exact abs_sub_le_iff.mpr ⟨by linarith [hg n m hn hm' he],
      by linarith [hg m n hm' hn he.symm]⟩
  · intro h
    exact hm.2 (fits_iff.mpr fun n m hn hm' he => (abs_le.mp (h n m hn hm' he)).2)

private theorem cap_bounded (f : ℕ → ℝ) (T : ℕ) (hc : ∀ n, |c n| ≤ B) :
    ∃ M : ℝ, ∀ n, |cap f c T n| ≤ M := by
  obtain ⟨A,hA⟩ := ((Set.finite_Iio T).image (fun n => |f n|)).bddAbove
  refine ⟨max A B,fun n => ?_⟩
  rw [cap]
  split
  · exact (hA ⟨n,‹n < T›,rfl⟩).trans (le_max_left _ _)
  · exact (hc n).trans (le_max_right _ _)

/-- An exact test that separates the known recurrent price from the new gaps. -/
theorem anchored_iff (hr : Returns W c) (hc : ∀ n, |c n| ≤ B) :
    radius W (cap f c T) N ≤ r ↔ radius W c N ≤ r ∧
      (∀ n m, N ≤ n → n < T → N ≤ m → m < T → W n = W m → |f n - f m| ≤ 2*r) ∧
      (∀ n j, N ≤ n → n < T → W n = W j → |f n - c j| ≤ 2*r) := by
  obtain ⟨M,hM⟩ := cap_bounded f T hc
  rw [radius_le_iff (fun n _ => hM n),radius_le_iff (fun n _ => hc n)]
  have cover (n : ℕ) : ∃ i, N ≤ i ∧ W n = W i ∧ c n = cap f c T i := by
    obtain ⟨i,hi,hw,hc'⟩ := hr n (max N T)
    have hTi := (le_max_right _ _).trans hi
    exact ⟨i,(le_max_left _ _).trans hi,hw,by rw [cap,if_neg (not_lt.mpr hTi),hc']⟩
  constructor
  · intro h
    refine ⟨?_,?_,?_⟩
    · intro n m _ _ he
      obtain ⟨i,hi,hwi,hci⟩ := cover n
      obtain ⟨j,hj,hwj,hcj⟩ := cover m
      rw [hci,hcj]
      exact h i j hi hj (hwi.symm.trans (he.trans hwj))
    · intro n m hn htn hm htm he
      simpa only [cap,if_pos htn,if_pos htm] using h n m hn hm he
    · intro n j hn htn he
      obtain ⟨i,hi,hwi,hci⟩ := cover j
      rw [hci]
      have h' := h n i hn hi (he.trans hwi)
      rwa [cap,if_pos htn] at h'
  · rintro ⟨h₀,h₁,h₂⟩ n m hn hm he
    unfold cap
    split <;> split
    · exact h₁ n m hn ‹_› hm ‹_› he
    · exact h₂ n m hn ‹_› he
    · rw [abs_sub_comm]
      exact h₂ m n hm ‹_› he.symm
    · exact h₀ n m hn hm he

/-- All gaps with at least one exceptional index, adjoining zero for empty windows. -/
def activeGaps (W : ℕ → α) (f c : ℕ → ℝ) (N T : ℕ) : Set ℝ :=
  {d | d = 0 ∨ ∃ n j, N ≤ n ∧ n < T ∧ W n = W j ∧
    (d = |f n - c j| ∨ (N ≤ j ∧ j < T ∧ d = |f n - f j|))}

/-- The recurrent floor and the largest compatible excursion give an exact maximum. -/
theorem anchored_max (hr : Returns W c) (hc : ∀ n, |c n| ≤ B) :
    radius W (cap f c T) N =
      max (radius W c N) (sSup (activeGaps W f c N T) / 2) := by
  have h := (anchored_iff (f := f) (N := N) (T := T) hr hc).mp le_rfl
  have h₀ := (radius_le_iff (fun n _ => hc n)).mp h.1 N N le_rfl le_rfl rfl
  have hbound : ∀ d ∈ activeGaps W f c N T, d ≤ 2 * radius W (cap f c T) N := by
    rintro _ (rfl | ⟨n,j,hn,ht,he,rfl | ⟨hj,htj,rfl⟩⟩)
    · exact (abs_nonneg _).trans h₀
    · exact h.2.2 n j hn ht he
    · exact h.2.1 n j hn ht hj htj he
  have hsup := csSup_le (show (activeGaps W f c N T).Nonempty from ⟨0,Or.inl rfl⟩) hbound
  have hle {d : ℝ} (hd : d ∈ activeGaps W f c N T) :
      d ≤ 2 * max (radius W c N) (sSup (activeGaps W f c N T) / 2) := by
    have h' := le_csSup (show BddAbove (activeGaps W f c N T) from ⟨_,hbound⟩) hd
    linarith [le_max_right (radius W c N) (sSup (activeGaps W f c N T) / 2)]
  refine le_antisymm ((anchored_iff hr hc).mpr ⟨le_max_left _ _,?_,?_⟩)
    (max_le h.1 (by linarith))
  · exact fun n m hn ht hm htm he => hle (Or.inr ⟨n,m,hn,ht,he,Or.inr ⟨hm,htm,rfl⟩⟩)
  · exact fun n j hn ht he => hle (Or.inr ⟨n,j,hn,ht,he,Or.inl rfl⟩)

end
end Joint
