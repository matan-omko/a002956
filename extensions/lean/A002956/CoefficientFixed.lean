import A002956.Majorant
import A002956.FixedDefects

namespace A002956.LiftedParts
open Filter Asymptotics Majorant
noncomputable section

def fixedTerm (g b n : ℕ) : ℝ :=
  if g∣n then (Nat.totient (n/g):ℝ) * partBound g (n/g) b (Nat.sqrt (n/g)) else 0

theorem fixed_half_powers {g q b : ℕ} (spare : b+2<q) :
    (partBound g q b (Nat.sqrt q):ℝ)*(q:ℝ)^((depth b:ℝ)/2) ≤
      price g b * partitionPart g (argument b q) := by
  have hh : partBound g q b (Nat.sqrt q) * (Nat.sqrt q+1)^depth b ≤
      Nat.card (KernelCode g)*partitions g b*partitions g (argument b q) := by
    by_cases hb : b=0
    · simp [hb,partBound,argument,depth]
    · simp only [partBound,argument,depth,if_neg hb,if_neg (show ¬(b=0 ∨ q≤b+2) by omega)]
      apply (Nat.le_div_iff_mul_le (by positivity)).mp
      exact min_le_right _ _
  apply (mul_le_mul_of_nonneg_left (sqrt_factor q (depth b))
    (Nat.cast_nonneg (α:=ℝ) (partBound g q b (Nat.sqrt q)))).trans
  unfold price partitionPart
  exact_mod_cast hh

end
end A002956.LiftedParts
