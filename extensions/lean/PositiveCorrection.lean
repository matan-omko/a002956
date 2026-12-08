import PositiveCaps
import A002956.ProfileRowKernel

/-! # The nonnegative modular correction

The full model is the exact finite sum over divisors, positive
saddles and retained defects. The zero saddle supplies the principal
model. Every remaining contribution is nonnegative.
-/

namespace A002956.Correction
noncomputable section
open Finset PositiveStencil

def saddle (m n g j : ℕ) : ℝ :=
  if 24*j < g then rowWeight n g *
    (zeroTerm n g j + ∑ b ∈ defects m g, defectTerm n g b j)
  else 0

def secondaryRow (m n g : ℕ) : ℝ := ∑ j ∈ range g, saddle m n g (j+1)
def secondary (m n : ℕ) : ℝ := ∑ g ∈ rows m n, secondaryRow m n g
def principal (m n : ℕ) : ℝ := ∑ g ∈ rows m n, saddle m n g 0
def full (m n : ℕ) : ℝ := ∑ g ∈ rows m n, ∑ j ∈ range (g+1), saddle m n g j

theorem split (m n : ℕ) : full m n = principal m n + secondary m n := by
  unfold full principal secondary secondaryRow
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro g _
  rw [sum_range_succ', add_comm]

theorem saddle_lower {m n g j : ℕ} (hn : 2*m^2 ≤ n) (hg : g ∈ rows m n)
    (hj : 24*j < g) : rowWeight n g * zeroTerm n g j ≤ saddle m n g j := by
  obtain ⟨hp,hd,_⟩ := row_mem hg
  have hn' : 0 < n := Nat.pos_of_ne_zero (Nat.mem_divisors.mp (mem_filter.mp hg).1).2
  rw [saddle, if_pos hj]
  apply mul_le_mul_of_nonneg_left _ (rowWeight_pos hn' hp hd).le
  exact le_add_of_nonneg_right (sum_nonneg fun b hb => defect_nonneg hn hg hb hj)

theorem saddle_nonneg {m n g : ℕ} (hn : 2*m^2 ≤ n) (hg : g ∈ rows m n)
    (j : ℕ) : 0 ≤ saddle m n g j := by
  by_cases hj : 24*j < g
  · obtain ⟨hp,hd,_⟩ := row_mem hg
    have hn' : 0 < n := Nat.pos_of_ne_zero (Nat.mem_divisors.mp (mem_filter.mp hg).1).2
    exact (mul_nonneg (rowWeight_pos hn' hp hd).le (zero_nonneg hn hg hj)).trans
      (saddle_lower hn hg hj)
  · simp [saddle,hj]

theorem secondaryRow_nonneg {m n g : ℕ} (hn : 2*m^2 ≤ n) (hg : g ∈ rows m n) :
    0 ≤ secondaryRow m n g :=
  sum_nonneg fun _ _ => saddle_nonneg hn hg _

theorem secondary_nonneg {m n : ℕ} (hn : 2*m^2 ≤ n) : 0 ≤ secondary m n :=
  sum_nonneg fun _ hg => secondaryRow_nonneg hn hg

theorem single_lower {m n g : ℕ} (hn : 2*m^2 ≤ n) (hg : g ∈ rows m n) (h : 24 < g) :
    rowWeight n g * zeroTerm n g 1 ≤ secondaryRow m n g := by
  apply (saddle_lower hn hg (show 24*1<g by omega)).trans
  exact single_le_sum (f := fun j => saddle m n g (j+1))
    (fun j _ => saddle_nonneg hn hg _) (mem_range.mpr (show 0 < g by omega))

theorem single_pos {m n g : ℕ} (hn : 2*m^2 ≤ n) (hg : g ∈ rows m n) (h : 24 < g) :
    0 < rowWeight n g * zeroTerm n g 1 := by
  obtain ⟨hp,hd,hl⟩ := row_mem hg
  have hn' : 0 < n := Nat.pos_of_ne_zero (Nat.mem_divisors.mp (mem_filter.mp hg).1).2
  have hx : 0 ≤ center n g 0 0 :=
    le_trans (by positivity) (room hn hp hd hl (by simp : g*0 ≤ m) (by simp : 0 ≤ g*0^2))
  haveI : Finite {v : Counts g // ZeroFree v} := ProfileRow.kernel_finite hp
  haveI : Nonempty {v : Counts g // ZeroFree v} :=
    ⟨⟨0,fun w hw _ => le_antisymm hw (fun _ => Nat.zero_le _)⟩⟩
  have hk : 0 < (Nat.card {v : Counts g // ZeroFree v} : ℝ) := by exact_mod_cast Nat.card_pos
  exact mul_pos (rowWeight_pos hn' hp hd)
    (mul_pos hk (bessel_pos (show 24*1 < g by omega) (first_partition g hp) hx))

theorem secondaryRow_pos_iff {m n g : ℕ} (hn : 2*m^2 ≤ n) (hg : g ∈ rows m n) :
    0 < secondaryRow m n g ↔ 24 < g := by
  constructor
  · intro he
    by_contra! hh
    have ht : secondaryRow m n g = 0 :=
      sum_eq_zero fun j _ => if_neg (show ¬ 24*(j+1) < g by omega)
    exact he.ne' ht
  · intro h
    exact (single_pos hn hg h).trans_le (single_lower hn hg h)

theorem secondary_pos_iff {m n : ℕ} (hn : 2*m^2 ≤ n) :
    0 < secondary m n ↔ ∃ g ∈ rows m n, 24 < g := by
  constructor
  · intro he
    by_contra! hh
    have ht : secondary m n = 0 := by
      apply sum_eq_zero
      intro g hg
      exact le_antisymm (le_of_not_gt (fun h => (not_lt.mpr (hh g hg))
        ((secondaryRow_pos_iff hn hg).mp h))) (secondaryRow_nonneg hn hg)
    exact he.ne' ht
  · rintro ⟨g,hg,h⟩
    exact ((secondaryRow_pos_iff hn hg).mpr h).trans_le
      (single_le_sum (f:=secondaryRow m n) (fun _ hx => secondaryRow_nonneg hn hx) hg)

end
end A002956.Correction
