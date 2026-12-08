import CapLarge
import CapOne

/-! # The total positive correction has at most linear amplification

A single-defect ledger has a distinguished color. For higher defects the
forbidden complementary pairs give enough differences to pay for every
ticket. The comparison is uniform in the saddle, including the principal one.
-/
namespace A002956.Correction
noncomputable section
open Finset PositiveStencil Shear ProfileRow
open scoped Classical
variable {g m n j : ℕ}

theorem one_defect (hn : capThreshold * m^2 ≤ n) (hg : g ∈ rows m n)
    (hb : 1 ∈ defects m g) (hj : 24*j < g) :
    defectTerm n g 1 j ≤ (2*(g:ℝ)) * zeroTerm n g j := by
  let f := bessel g j (partitions g j)
  let y := center n g 0 0
  let K : ℝ := Nat.card {v : Counts g // ZeroFree v}
  have h2 := threshold_small hn
  obtain ⟨hp,hd,hl⟩ := row_mem hg
  have hr : 48*(g*1*2)^2 ≤ n := by
    rw [mul_one,mul_comm g,mul_pow,←mul_assoc]
    exact (Nat.mul_le_mul (show 48*2^2 ≤ capThreshold by unfold capThreshold; norm_num)
      (Nat.pow_le_pow_left hl 2)).trans hn
  have hx : ((n/g:ℕ):ℝ)/4 ≤ y :=
    room h2 hp hd hl (by simp : g*0 ≤ m) (by simp : 0 ≤ g*0^2)
  have hdbl : f (y+1) ≤ 2 * f y := by
    have hh := row_bound (b:=1) (r:=2) hd hj (partitions g j) hx [1] (by simp) hr
    norm_num [mixed,difference] at hh
    unfold f
    linarith
  have hk : 0 ≤ K := Nat.cast_nonneg _
  calc
    _ = ∑ x : Pos g 1, (Fintype.card {v : Balance.Ledger g 1 // Admissible (reach x) v}:ℝ) *
          cap n j x := by
      rw [defectTerm,Fintype.sum_sigma]
      simp
    _ ≤ ∑ x : Pos g 1, K*g * cap n j x := by
      apply sum_le_sum
      intro x _
      have hu : (Fintype.card {v : Balance.Ledger g 1 // Admissible (reach x) v}:ℝ) ≤ K*g :=
        by unfold K; exact_mod_cast one_ledger hp x
      exact mul_le_mul_of_nonneg_right hu (cap_bounds h2 hg hb hj x hr).1
    _ ≤ K*g*(2*f y) := by
      rw [←mul_sum]
      exact mul_le_mul_of_nonneg_left ((all_one_caps h2 hg hj).trans hdbl) (by positivity)
    _ = _ := by change K*g*(2*f y) = 2*g*(K*f y); ring

theorem total_defects (hn : capThreshold * m^2 ≤ n) (hg : g ∈ rows m n)
    (hj : 24*j < g) :
    (∑ b ∈ defects m g, defectTerm n g b j) ≤ ((m:ℝ) + 2*g) * zeroTerm n g j := by
  have h0 := zero_nonneg (threshold_small hn) hg hj
  have hc : (defects m g).card ≤ m := by
    apply (card_filter_le _ _).trans
    simp
  have he : (∑ b ∈ (defects m g).erase 1, defectTerm n g b j) ≤ m * zeroTerm n g j := by
    calc
      _ ≤ ∑ _b ∈ (defects m g).erase 1, zeroTerm n g j := by
        apply sum_le_sum
        intro b hb
        obtain ⟨hneq,hb⟩ := mem_erase.mp hb
        have hp := (mem_Icc.mp (mem_filter.mp hb).1).1
        exact big_defect hn hg hb hj (by omega)
      _ ≤ _ := by
        rw [sum_const,nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right
          (by exact_mod_cast (card_le_card (erase_subset 1 (defects m g))).trans hc) h0
  rw [add_mul]
  by_cases hb : 1 ∈ defects m g
  · rw [← sum_erase_add _ _ hb]
    exact add_le_add he (one_defect hn hg hb hj)
  · rw [erase_eq_of_not_mem hb] at he
    exact he.trans (le_add_of_nonneg_right (by positivity))

theorem secondaryRow_linear (hn : capThreshold * m^2 ≤ n) (hg : g ∈ rows m n) :
    secondaryRow m n g ≤ (1+(m:ℝ)+2*g) * rowWeight n g *
      ∑ j ∈ range g, (if 24*(j+1)<g then zeroTerm n g (j+1) else 0) := by
  have hn' : 0 < n := Nat.pos_of_ne_zero (Nat.mem_divisors.mp (mem_filter.mp hg).1).2
  obtain ⟨hp,hd,_⟩ := row_mem hg
  have hw := rowWeight_pos hn' hp hd
  rw [secondaryRow,mul_sum]
  apply sum_le_sum
  intro j _
  by_cases hj : 24*(j+1)<g
  · rw [saddle,if_pos hj,if_pos hj]
    apply le_trans (mul_le_mul_of_nonneg_left
      (add_le_add_left (total_defects hn hg hj) (zeroTerm n g (j+1))) hw.le)
    exact le_of_eq (by ring)
  · simp [saddle,hj]

theorem secondaryRow_upper (hn : capThreshold * m^2 ≤ n) (hg : g ∈ rows m n) :
    secondaryRow m n g ≤ ((n:ℝ)+1)^3 * rowWeight n g *
      ∑ j ∈ range g, (if 24*(j+1)<g then zeroTerm n g (j+1) else 0) := by
  obtain ⟨hp,hd,hl⟩ := row_mem hg
  have hn' : 0 < n := Nat.pos_of_ne_zero (Nat.mem_divisors.mp (mem_filter.mp hg).1).2
  have h2 := threshold_small hn
  have hm : (m:ℝ) ≤ n := by exact_mod_cast (show m ≤ n by nlinarith)
  have hgm : (g:ℝ) ≤ m := by exact_mod_cast hl
  apply (secondaryRow_linear hn hg).trans
  apply mul_le_mul_of_nonneg_right _ (sum_nonneg fun j _ => ?_)
  · apply mul_le_mul_of_nonneg_right _ (rowWeight_pos hn' hp hd).le
    linarith [sq_nonneg (n:ℝ),pow_nonneg (Nat.cast_nonneg (α:=ℝ) n) 3]
  · split
    · exact zero_nonneg h2 hg ‹_›
    · exact le_rfl

end
end A002956.Correction
