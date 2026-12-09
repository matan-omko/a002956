import TwoEnds

/-! # Optimal scalar prediction from a finite list and two endpoints -/
namespace Joint
noncomputable section

variable {α : Type*} {W : ℕ → α} {z f c lo hi : ℕ → ℝ}
  {N T : ℕ} {A B δ : ℝ}

/-- The finite list in one observed state with a single endpoint adjoined. -/
def edgeSet (W : ℕ → α) (f e : ℕ → ℝ) (N T j : ℕ) : Set ℝ :=
  insert (e j) (f '' {i | N ≤ i ∧ i < T ∧ W i = W j})

theorem edgeSet_finite {e : ℕ → ℝ} {j : ℕ} : (edgeSet W f e N T j).Finite :=
  (((Set.finite_Iio T).subset (show {i | N ≤ i ∧ i < T ∧ W i = W j} ⊆ Set.Iio T
    from fun _ h => h.2.1)).image f).insert _

open Classical in
/-- Only the observed state enters the decoder. At an unrealized state use zero. -/
def midrange (W : ℕ → α) (f lo hi : ℕ → ℝ) (N T : ℕ) (y : α) : ℝ :=
  if h : ∃ j, W j = y then
    (sInf (edgeSet W f lo N T h.choose) + sSup (edgeSet W f hi N T h.choose)) / 2
  else 0

variable (hr : Returns W c) (hc : ∀ n, |c n| ≤ B)
  (he : ∀ n v r, (∀ j, W j = W n → |v - c j| ≤ 2*r) ↔
    v - lo n ≤ 2*r ∧ hi n - v ≤ 2*r)

include hr he in
theorem edgeSet_iff (j : ℕ) (v r : ℝ) :
    (∀ i, N ≤ i → W i = W j → |v - cap f c T i| ≤ r) ↔
      v - r ≤ sInf (edgeSet W f lo N T j) ∧ sSup (edgeSet W f hi N T j) ≤ v + r := by
  have h := he j v (r/2)
  rw [show 2 * (r/2) = r by linarith] at h
  have ne (e : ℕ → ℝ) : (edgeSet W f e N T j).Nonempty := ⟨_,Set.mem_insert _ _⟩
  rw [le_csInf_iff edgeSet_finite.bddBelow (ne lo),csSup_le_iff edgeSet_finite.bddAbove (ne hi)]
  constructor
  · intro ha
    have hl := h.mp (by
      intro k hk
      obtain ⟨i,hi,hw,he'⟩ := hr k (max N T)
      have hi' := ha i ((le_max_left _ _).trans hi) (hw.symm.trans hk)
      rwa [cap,if_neg (not_lt.mpr ((le_max_right _ _).trans hi)),← he'] at hi')
    constructor <;> rintro _ (rfl | ⟨i,⟨hn,ht,hw⟩,rfl⟩)
    · linarith
    · have hh := ha i hn hw
      rw [cap,if_pos ht] at hh
      linarith [(abs_le.mp hh).2]
    · linarith
    · have hh := ha i hn hw
      rw [cap,if_pos ht] at hh
      linarith [(abs_le.mp hh).1]
  · rintro ⟨h₁,h₂⟩ i hn hw
    rw [cap]
    split
    · have hm : ∀ e, f i ∈ edgeSet W f e N T j :=
        fun _ => Set.mem_insert_of_mem _ ⟨i,⟨hn,‹_›,hw⟩,rfl⟩
      rw [abs_le]
      constructor <;> linarith [h₁ _ (hm lo),h₂ _ (hm hi)]
    · have hL := h₁ (lo j) (Set.mem_insert _ _)
      have hH := h₂ (hi j) (Set.mem_insert _ _)
      exact h.mpr ⟨by linarith,by linarith⟩ i hw

include hr hc he

theorem midrange_optimal (n : ℕ) (hn : N ≤ n) :
    |cap f c T n - midrange W f lo hi N T (W n)| ≤ radius W (cap f c T) N := by
  obtain ⟨D,hD⟩ := ((Set.finite_Iio T).image (fun k => |f k|)).bddAbove
  have hb : ∀ i, N ≤ i → |cap f c T i| ≤ max D B := by
    intro i _
    rw [cap]
    split
    · exact (hD ⟨i,‹_›,rfl⟩).trans (le_max_left _ _)
    · exact (hc i).trans (le_max_right _ _)
  obtain ⟨g,hg⟩ := (minimax (W := W) hb).1
  have h : ∃ j, W j = W n := ⟨n,rfl⟩
  have hs := (edgeSet_iff (N := N) (T := T) (f := f) hr he h.choose (g (W h.choose))
    (radius W (cap f c T) N)).mp (fun i hi hw => by rw [← hw,abs_sub_comm]; exact hg i hi)
  rw [midrange,dif_pos h,abs_sub_comm]
  exact (edgeSet_iff hr he h.choose _ _).mpr (by constructor <;> linarith) n hn h.choose_spec.symm

theorem midrange_transfer (hz : ∀ n, N ≤ n → |z n| ≤ A)
    (hd : ∀ n, N ≤ n → |z n - cap f c T n| ≤ δ) (n : ℕ) (hn : N ≤ n) :
    |z n - midrange W f lo hi N T (W n)| ≤ radius W z N + 2*δ := by
  have h := (abs_sub_le_iff.mp (radius_perturb W hz hd)).2
  apply (abs_sub_le _ (cap f c T n) _).trans
  linarith [hd n hn,midrange_optimal (T := T) (f := f) hr hc he n hn]

end
end Joint
