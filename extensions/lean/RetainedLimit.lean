import Retained
import LocalizationRate

/-! The sharp stencil cutoff is squeezed between two geometric windows.
This avoids any bound on an omitted-record tail. -/
namespace A002956.GeometricSieve
open Finset Filter Asymptotics Real Descent Correction
noncomputable section

theorem retained_lower (δ : ℝ) (n : ℕ) :
    windowCount (δ/4) n ≤ retained ⌊δ * √(n:ℝ)⌋₊ n := by
  let m := ⌊δ * √(n:ℝ)⌋₊
  rw [windowCount,retained,Correction.rows,sum_filter]
  apply sum_le_sum
  intro g hg
  have hp := Nat.pos_of_mem_divisors hg
  have key (b : ℕ) (hb : b ∈ range (height (δ/4) n g)) : 4*(g*(1+b)) ≤ m := by
    apply Nat.le_floor
    push_cast
    linarith [(mem_window hp).mp hb]
  split
  · apply Nat.mul_le_mul_left
    apply sum_le_sum_of_subset
    intro b hb
    by_cases h : b=0
    · exact mem_insert.mpr (Or.inl h)
    have hh := key b hb
    rw [Nat.mul_add,Nat.mul_one] at hh
    have h1 : b ≤ g*b := Nat.le_mul_of_pos_left b hp
    have h2 := Nat.mul_le_mul_left g (Nat.sub_le b 1)
    exact mem_insert.mpr (Or.inr (mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,by omega⟩,by omega⟩))
  · next h =>
      have hz : height (δ/4) n g = 0 := by
        by_contra he
        have hh := key 0 (mem_range.mpr (Nat.pos_of_ne_zero he))
        simp only [add_zero,mul_one] at hh
        omega
      simp [hz]

theorem retained_upper {δ : ℝ} (hd : 0 < δ) (n : ℕ) :
    retained ⌊δ * √(n:ℝ)⌋₊ n ≤ windowCount (2*δ) n := by
  let m := ⌊δ * √(n:ℝ)⌋₊
  rw [windowCount,retained,Correction.rows,sum_filter]
  apply sum_le_sum
  intro g hg
  have hp := Nat.pos_of_mem_divisors hg
  split
  · next h =>
      apply Nat.mul_le_mul_left
      apply sum_le_sum_of_subset
      intro b hb
      have h1 : g*b ≤ m := by
        rcases mem_insert.mp hb with rfl|hb
        · simp
        exact defect_le hb
      have he : g*(1+b) ≤ 2*m := by rw [Nat.mul_add,Nat.mul_one]; omega
      apply (mem_window hp).mpr
      have hx := (Nat.cast_le (α:=ℝ)).mpr he
      push_cast at hx
      have hm : (m:ℝ) ≤ δ * √(n:ℝ) := Nat.floor_le (by positivity)
      linarith
  · exact Nat.zero_le _

theorem retained_estimate :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ →
      ∃ η : ℝ, 0 < η ∧ (fun n => actual n - retained ⌊δ * √(n:ℝ)⌋₊ n) =O[atTop]
        (fun n : ℕ => Z n * exp (-(η*√n))) := by
  obtain ⟨u,hu,h⟩ := exponential_localization
  refine ⟨u/2,by positivity,fun δ hd hδ => ?_⟩
  obtain ⟨x,hx,hl⟩ := h (δ/4) (by positivity) (by linarith)
  obtain ⟨y,hy,hr⟩ := h (2*δ) (by positivity) (by linarith)
  refine ⟨min x y,lt_min hx hy,?_⟩
  obtain ⟨C,hC⟩ := isBigO_iff.mp (hl.trans (slower (min_le_left x y)))
  obtain ⟨D,hD⟩ := isBigO_iff.mp (hr.trans (slower (min_le_right x y)))
  refine isBigO_iff.mpr ⟨max C D,?_⟩
  filter_upwards [hC,hD] with n hc hD'
  rw [Real.norm_eq_abs,abs_le]
  rw [Real.norm_eq_abs,abs_le] at hc hD'
  have h1 := Nat.cast_le (α:=ℝ) |>.mpr (retained_lower δ n)
  have h2 := Nat.cast_le (α:=ℝ) |>.mpr (retained_upper hd n)
  exact ⟨(neg_le_neg (mul_le_mul_of_nonneg_right (le_max_right C D) (norm_nonneg _))).trans
    (hD'.1.trans (sub_le_sub_left h2 _)), (sub_le_sub_left h1 _).trans (hc.2.trans
      (mul_le_mul_of_nonneg_right (le_max_left C D) (norm_nonneg _)))⟩
end
end A002956.GeometricSieve
