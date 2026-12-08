import A002956.AllColors

namespace A002956.AllColors
open Elementary Filter Topology Finset
noncomputable section

/-- The factors in the elementary product describe precisely when the
asymptotic series terminates. -/
theorem term_zero_iff (g h : ℕ) :
    term g h 1 = 0 ↔ Odd g ∧ (g+1)/2 < h := by
  have hn : (-1:ℝ)^h / (↑h.factorial * (8*1)^h) ≠ 0 :=
    div_ne_zero (pow_ne_zero _ (by norm_num)) (by positivity)
  rw [term,mul_eq_zero,or_iff_right hn,prod_eq_zero_iff]
  constructor
  · rintro ⟨i,hi,he⟩
    have h₁ : 0 ≤ 2*((i:ℝ)+1)-1 := by linarith [(Nat.cast_nonneg (α:=ℝ) i)]
    have h₂ := (sq_eq_sq₀ (by positivity) h₁).mp (sub_eq_zero.mp he)
    have h₃ : g+2=2*i+1 := by
      exact_mod_cast (show (g:ℝ)+2=2*i+1 by linarith)
    rw [mem_range] at hi
    exact ⟨⟨i-1,by omega⟩,by omega⟩
  · rintro ⟨⟨r,rfl⟩,hh⟩
    refine ⟨r+1,mem_range.mpr (by omega),?_⟩
    push_cast
    ring

/-- The explicit d-th truncation, with coefficients given by a finite product. -/
def expansion (g d : ℕ) (x : ℝ) : ℝ := ∑ h ∈ range (d+1), term g h x

theorem term_scaling (g h : ℕ) (x : ℝ) :
    term g h 1 / x^h = term g h x := by
  simp only [term,mul_one,mul_pow,div_eq_mul_inv,mul_inv_rev]
  ring

theorem odd_stabilization {g : ℕ} (hg : Odd g) {d : ℕ} (hd : (g+1)/2 ≤ d) (x : ℝ) :
    expansion g d x = expansion g ((g+1)/2) x := by
  unfold expansion
  symm
  apply sum_subset (range_mono (Nat.succ_le_succ hd))
  intro h _ hh
  rw [mem_range] at hh
  rw [←term_scaling, (term_zero_iff g h).mpr ⟨hg,by omega⟩,zero_div]

end
end A002956.AllColors
