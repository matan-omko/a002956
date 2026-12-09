import Anchored

/-! # A finite maximum with two recurrent endpoints per observed state -/
namespace Joint
noncomputable section

variable {α : Type*} {W : ℕ → α} {f c lo hi : ℕ → ℝ}
  {N T : ℕ} {B : ℝ}

/-- Each ordered pair contributes the gap between its values and the
two signed gaps from its first value to the recurrent endpoints.
Pairs include the diagonal, so a solitary sample is covered as well. -/
def liveGaps (W : ℕ → α) (f lo hi : ℕ → ℝ) (N T : ℕ) : Set ℝ :=
  {d | d = 0 ∨ ∃ n m, N ≤ n ∧ n < T ∧ N ≤ m ∧ m < T ∧ W n = W m ∧
    d = max (f n - f m) (max (f n - lo n) (hi n - f n))}

theorem liveGaps_finite : (liveGaps W f lo hi N T).Finite := by
  let g (x : ℕ × ℕ) := max (f x.1 - f x.2) (max (f x.1 - lo x.1) (hi x.1 - f x.1))
  have h := Set.finite_Ico N T
  apply (((h.prod h).image g).insert 0).subset
  rintro _ (rfl | ⟨n,m,hn,ht,hm,ht',_,rfl⟩)
  · exact Set.mem_insert _ _
  · exact Set.mem_insert_of_mem _ ⟨(n,m),⟨⟨hn,ht⟩,⟨hm,ht'⟩⟩,rfl⟩

/-- No period length enters the formula. The second term is a maximum
over a finite list formed solely from the exceptional inputs. -/
theorem anchored_two (hr : Returns W c) (hc : ∀ n, |c n| ≤ B)
    (he : ∀ n v r, (∀ j, W j = W n → |v - c j| ≤ 2*r) ↔
      v - lo n ≤ 2*r ∧ hi n - v ≤ 2*r) :
    radius W (cap f c T) N =
      max (radius W c N) (sSup (liveGaps W f lo hi N T) / 2) := by
  let S := liveGaps W f lo hi N T
  let R := radius W (cap f c T) N
  let M := max (radius W c N) (sSup S / 2)
  have h := (anchored_iff (f := f) (N := N) (T := T) hr hc).mp le_rfl
  have hsup : sSup S ≤ 2 * R := by
    apply csSup_le (show S.Nonempty from ⟨0,Or.inl rfl⟩)
    rintro _ (rfl | ⟨n,m,hn,ht,hm,ht',hw,rfl⟩)
    · exact (abs_nonneg _).trans
        ((radius_le_iff (fun n _ => hc n)).mp h.1 N N le_rfl le_rfl rfl)
    · have hh := (he n (f n) R).mp (fun j hj => h.2.2 n j hn ht hj.symm)
      exact max_le ((abs_le.mp (h.2.1 n m hn ht hm ht' hw)).2) (max_le hh.1 hh.2)
  have bound (n m : ℕ) (hn : N ≤ n) (ht : n < T) (hm : N ≤ m) (ht' : m < T)
      (hw : W n = W m) : f n - f m ≤ 2*M ∧ (f n - lo n ≤ 2*M ∧ hi n - f n ≤ 2*M) := by
    have hd : max (f n - f m) (max (f n - lo n) (hi n - f n)) ∈ S :=
      Or.inr ⟨n,m,hn,ht,hm,ht',hw,rfl⟩
    have hb : BddAbove S := liveGaps_finite.bddAbove
    rw [← max_le_iff, ← max_le_iff]
    exact (le_csSup hb hd).trans (by
      have hM : sSup S / 2 ≤ M := le_max_right _ _
      linarith)
  change R = M
  refine le_antisymm ((anchored_iff hr hc).mpr ⟨le_max_left _ _,?_,?_⟩)
    (max_le h.1 (by linarith))
  · exact fun n m hn ht hm ht' hw => abs_sub_le_iff.mpr
      ⟨(bound n m hn ht hm ht' hw).1,(bound m n hm ht' hn ht hw.symm).1⟩
  · exact fun n j hn ht hw => (he n (f n) M).mpr (bound n n hn ht hn ht rfl).2 j hw.symm

end
end Joint
