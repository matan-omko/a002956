import CorrectionDefs
import A002956.ShearDefs

/-! # A nonnegative realization of the actual signed cap products

For each uncapped entry of size i, the factor (1−Y^(-i))
is evaluated as a positive forward difference starting i units lower.
The index type is the same finite ticket as in the signed expansion.
-/

namespace A002956.Correction
noncomputable section
open Finset PositiveStencil
open scoped Classical

variable {g b : ℕ}

def steps (x : Shear.Pos g b) : List ℕ :=
  (((List.finRange b).product (List.finRange g)).filter
    (fun i => decide ((x i).val < b/(i.1.val+1)))).map (fun i => i.1.val+1)

def removed (x : Shear.Pos g b) : ℕ :=
  ∑ i : Shear.Idx g b, (i.1.val+1) *
    ((x i).val + if (x i).val < b/(i.1.val+1) then 1 else 0)

theorem steps_le (x : Shear.Pos g b) : ∀ h ∈ steps x, h ≤ b := by
  intro h hh
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hh
  exact i.1.isLt

theorem removed_le (x : Shear.Pos g b) : removed x ≤ g*b^2 := by
  unfold removed
  apply le_trans (b := ∑ _i : Shear.Idx g b, b)
  · apply sum_le_sum
    intro i _
    apply le_trans _ (Nat.mul_div_le b (i.1.val+1))
    apply Nat.mul_le_mul_left
    have he := (x i).isLt
    split <;> omega
  · simp [Shear.Idx, sq, mul_comm, mul_assoc, mul_left_comm]

def cap (n j : ℕ) (x : Shear.Pos g b) :=
  mixed (steps x) (bessel g j (partitions g j)) (center n g b (removed x))

def defectTerm (n g b j : ℕ) : ℝ := ∑ t : Shear.Ticket g b, cap n j t.1

theorem cap_bounds {m n j r : ℕ} (hn : 2*m^2 ≤ n) (hg : g ∈ rows m n)
    (hb : b ∈ defects m g) (hj : 24*j < g) (x : Shear.Pos g b) (hr : 48*(g*b*r)^2 ≤ n) :
    0 ≤ cap n j x ∧ (r:ℝ)^(steps x).length * cap n j x ≤
      2^(steps x).length * bessel g j (partitions g j) (center n g b (removed x)) := by
  obtain ⟨hp,hd,hl⟩ := row_mem hg
  have hx : ((n/g:ℕ):ℝ)/4 ≤ center n g b (removed x) :=
    room hn hp hd hl (defect_le hb) (removed_le x)
  exact ⟨bessel_positive hj _ _ _ (le_trans (by positivity) hx),
    row_bound hd hj _ hx _ (steps_le x) hr⟩

theorem defect_nonneg {m n j : ℕ} (hn : 2*m^2 ≤ n) (hg : g ∈ rows m n)
    (hb : b ∈ defects m g) (hj : 24*j < g) : 0 ≤ defectTerm n g b j := by
  exact sum_nonneg fun t _ => (cap_bounds (r:=0) hn hg hb hj t.1 (by simp)).1

end
end A002956.Correction
