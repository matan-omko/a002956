import A002956.Conclusion
import A002956.CoefficientFixed

namespace A002956.SieveRates
open Filter Asymptotics Finset Elementary Descent LiftedParts
noncomputable section

def marking (A n g b : ℕ) :=
  if g+b ≤ A then Nat.sqrt (n/g) else Sparse.cutoff (1/800000) n

def retainedBound (g b n : ℕ) : ℝ :=
  if g ∣ n then ((n/g).totient:ℝ)*Majorant.partBound g (n/g) b (Nat.sqrt (n/g)) else 0

theorem retain_nonneg (g b n : ℕ) : 0 ≤ retainedBound g b n := by
  unfold retainedBound; split <;> positivity

theorem sum_clip (s t : Finset ℕ) (f : ℕ → ℝ) (hf : ∀ i, 0≤f i) :
    (∑ i ∈ s, if i ∈ t then f i else 0) ≤ ∑ i ∈ t, f i := by
  rw [← sum_filter]
  exact sum_le_sum_of_subset_of_nonneg (fun _ h => (mem_filter.mp h).2) (fun i _ _ => hf i)

end
end A002956.SieveRates
