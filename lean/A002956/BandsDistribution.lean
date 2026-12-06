import A002956.BandsArithmetic
import A002956.DistributionAllMean
import A002956.SecondOrder

namespace A002956.SecondOrder
open Filter Topology Finset
noncomputable section

/-- Fluctuation of the atom count around the elementary leading term. -/
def deviation (n : ℕ) : ℝ :=
  (n:ℝ)^(1/4:ℝ)*(actual n / Leading.main n - 1)

theorem deviation_limit : Tendsto (fun n => deviation n - oscillation n) atTop (𝓝 0) :=
  correction

theorem limit_odd : Tendsto (fun k : ℕ => deviation (2*k+1)) atTop (𝓝 0) :=
  band_odd deviation_limit

theorem limit_four_mul :
    Tendsto (fun k : ℕ => deviation (4*k)) atTop (𝓝 ((32/3:ℝ)^(1/4:ℝ)/2)) :=
  band_zero deviation_limit

theorem limit_four_mul_add_two :
    Tendsto (fun k : ℕ => deviation (4*k+2)) atTop (𝓝 ((32/3:ℝ)^(1/4:ℝ))) :=
  band_two deviation_limit

theorem oscillation_by_residue {n : ℕ} (hn : 0<n) :
    oscillation n = if 4 ∣ n then (32/3:ℝ)^(1/4:ℝ)/2 else
      if 2 ∣ n then (32/3:ℝ)^(1/4:ℝ) else 0 := by
  split
  · next h4 =>
    obtain ⟨k,rfl⟩ := h4
    exact oscillation_zero (by omega)
  · split
    · rw [show n=4*(n/4)+2 by omega,oscillation_two]
    · next h2 => rw [oscillation,if_neg h2]

/-- The empirical measures have three limiting atoms with weights
one half, one quarter, one quarter. The averages run from 1 to N
and N ranges over all natural numbers. -/
theorem empirical_distribution (f : ℝ → ℝ) (hf : Continuous f) :
    Tendsto (fun N : ℕ => (N:ℝ)⁻¹ * ∑ i ∈ range N, f (deviation (i+1))) atTop
      (𝓝 (f 0 / 2 + f ((32/3:ℝ)^(1/4:ℝ)) / 4 + f ((32/3:ℝ)^(1/4:ℝ)/2) / 4)) := by
  -- The totient ratio at n = 0 is exceptional, so fill in residue 0
  -- using its value at positive multiples of 4.
  let C := (32/3:ℝ)^(1/4:ℝ)
  let R := fun n : ℕ => if 4 ∣ n then C/2 else if 2 ∣ n then C else 0
  have hR : Function.Periodic R 4 := by
    intro n
    simp only [R,show 4 ∣ n+4 ↔ 4 ∣ n by omega,show 2 ∣ n+4 ↔ 2 ∣ n by omega]
  have h : Tendsto (fun n => deviation n - R n) atTop (𝓝 0) := by
    apply deviation_limit.congr'
    filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    exact congrArg (deviation n - ·) (oscillation_by_residue hn)
  have hm := DistributionAll.empirical (by decide : 0<4) hR h f hf
  have he : (↑(4:ℕ):ℝ)⁻¹ * ∑ r ∈ range 4, f (R r) =
      f 0 / 2 + f C / 4 + f (C/2) / 4 := by
    norm_num [sum_range_succ,R]
    ring
  rwa [he] at hm

end
end A002956.SecondOrder
