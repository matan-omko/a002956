import A002956.ProgressionGcd
import A002956.DistributionAllMean
import A002956.PowerMain

/-! The joint distribution of all coefficients through a fixed order. -/

namespace A002956.Power

open Filter Topology Finset
noncomputable section

variable {a : ℕ → ℕ → ℝ}

/-- A complete period contains precisely this many copies of a given vector. -/
theorem Local.vector_fiber_card (ha : Local a) (K n : ℕ) :
    #{m ∈ range (modulus K) | vector a K m = vector a K n} =
      Nat.totient (modulus K / n.gcd (modulus K)) := by
  rw [Nat.totient_div_of_dvd (Nat.gcd_dvd_right _ _)]
  apply congrArg Finset.card
  apply filter_congr
  intro m _
  rw [ha.vector_eq_iff, Nat.gcd_comm m (modulus K)]

theorem Local.vector_periodic (ha : Local a) (K : ℕ) :
    Function.Periodic (vector a K) (modulus K) := by
  intro m
  exact (ha.vector_eq_iff K _ _).mpr (Nat.gcd_add_self_left _ _)

/-- The natural frequency of any coefficient vector, sampling at 1 through N. -/
theorem Local.vector_frequency (ha : Local a) (K n : ℕ) :
    Tendsto (fun N : ℕ =>
      (#{i ∈ range N | vector a K (i+1) = vector a K n} : ℝ) / N) atTop
      (𝓝 ((Nat.totient (modulus K / n.gcd (modulus K)) : ℝ) / modulus K)) := by
  let R (m : ℕ) := if vector a K m = vector a K n then (1 : ℝ) else 0
  have hR : Function.Periodic R (modulus K) := by
    intro m
    simp only [R, ha.vector_periodic K m]
  have ht := DistributionAll.periodic_mean (modulus_pos K) hR
  simpa only [R, sum_boole, ha.vector_fiber_card, div_eq_inv_mul] using ht

/-- Grouping one period by gcd gives a divisor sum with totient weights. -/
theorem Local.vector_sum (ha : Local a) (K : ℕ) (F : (Fin (K+1) → ℝ) → ℝ) :
    (∑ m ∈ range (modulus K), F (vector a K m)) =
      ∑ d ∈ (modulus K).divisors, (Nat.totient (modulus K / d) : ℝ) * F (vector a K d) := by
  have hmaps (m : ℕ) (_ : m ∈ range (modulus K)) :
      (modulus K).gcd m ∈ (modulus K).divisors :=
    Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_left _ _, (modulus_pos K).ne'⟩
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  apply sum_congr rfl
  intro d hd
  have hdiv := (Nat.mem_divisors.mp hd).1
  rw [Nat.totient_div_of_dvd hdiv, ← nsmul_eq_mul, ← Finset.sum_const]
  apply sum_congr rfl
  intro m hm
  apply congrArg F
  rw [ha.vector_eq_iff, Nat.gcd_comm m, Nat.gcd_eq_left hdiv]
  exact (mem_filter.mp hm).2

/-- An arbitrary observable of the coefficient vector has this limiting mean.
No continuity assumption is needed since there are finitely many vectors. -/
theorem Local.vector_mean (ha : Local a) (K : ℕ) (F : (Fin (K+1) → ℝ) → ℝ) :
    Tendsto (fun N : ℕ => (N:ℝ)⁻¹ * ∑ i ∈ range N, F (vector a K (i+1))) atTop
      (𝓝 ((modulus K : ℝ)⁻¹ * ∑ d ∈ (modulus K).divisors,
        (Nat.totient (modulus K / d) : ℝ) * F (vector a K d))) := by
  rw [← ha.vector_sum K F]
  exact DistributionAll.periodic_mean (modulus_pos K)
    (R := fun n => F (vector a K n)) (fun n => congrArg F (ha.vector_periodic K n))

end
end A002956.Power

/-! Joint limiting law of the normalized remainders through any fixed order. -/

namespace A002956.Power

open Filter Topology Finset
noncomputable section

variable {a : ℕ → ℕ → ℝ}

/-- At order k remove the terms of lower order and divide by the kth power of x.
The zeroth entry is the original normalized count. -/
def observed (a : ℕ → ℕ → ℝ) (K n : ℕ) (k : Fin (K+1)) :=
  (normalized n - ∑ i ∈ range k.val, C a i n * x n^i) / x n^k.val

theorem Local.observed_limit (ha : Local a) (K : ℕ) :
    Tendsto (fun n => observed a K n - vector a K n) atTop (𝓝 0) := by
  apply tendsto_pi_nhds.mpr
  intro k
  apply ((ha.good.little k.val).tendsto_div_nhds_zero).congr'
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  have hx : 0 < x n := by unfold x; positivity
  simp only [trunc, sum_range_succ, ← sub_sub, sub_div,
    mul_div_cancel_right₀ _ (pow_pos hx _).ne', Pi.sub_apply, observed, vector]

/-- Every continuous observable of the full vector converges in empirical
mean to the finite distribution on divisors with totient weights. -/
theorem Local.observed_mean (ha : Local a) (K : ℕ) (F : (Fin (K+1) → ℝ) → ℝ)
    (hF : Continuous F) :
    Tendsto (fun N : ℕ => (N:ℝ)⁻¹ * ∑ i ∈ range N, F (observed a K (i+1))) atTop
      (𝓝 ((modulus K : ℝ)⁻¹ * ∑ d ∈ (modulus K).divisors,
        (Nat.totient (modulus K / d) : ℝ) * F (vector a K d))) := by
  have h := ha.observed_limit K
  have one (r : ℕ) :
      Tendsto (fun n => F (observed a K n - vector a K n + vector a K r) -
        F (vector a K r)) atTop (𝓝 0) := by
    have ht := (hF.tendsto (0 + vector a K r)).comp (h.add_const (vector a K r))
    rw [zero_add] at ht
    simpa only [Function.comp_apply,sub_self] using ht.sub_const (F (vector a K r))
  have hd : Tendsto (fun n => F (observed a K n) - F (vector a K n)) atTop (𝓝 0) := by
    intro S hS
    have hu : ∀ᶠ n in atTop, ∀ r ∈ range (modulus K),
        F (observed a K n - vector a K n + vector a K r) - F (vector a K r) ∈ S :=
      (eventually_all _).mpr fun r _ => (one r).eventually hS
    change ∀ᶠ n in atTop, F (observed a K n) - F (vector a K n) ∈ S
    filter_upwards [hu] with n hn
    simpa only [(ha.vector_periodic K).map_mod_nat,sub_add_cancel] using
      hn (n % modulus K) (mem_range.mpr (Nat.mod_lt n (modulus_pos K)))
  have ht := ((hd.comp (tendsto_add_atTop_nat 1)).cesaro).add (ha.vector_mean K F)
  rw [zero_add] at ht
  apply ht.congr'
  filter_upwards with N
  simp only [Function.comp_apply,sum_sub_distrib,mul_sub,sub_add_cancel]

theorem Local.observed_progression (ha : Local a) (K r : ℕ) :
    Tendsto (fun i : ℕ => observed a K (r+i*modulus K)) atTop (𝓝 (vector a K r)) := by
  have he : Tendsto (fun i : ℕ => r+i*modulus K) atTop atTop :=
    tendsto_atTop_mono (fun i => (Nat.le_mul_of_pos_right i (modulus_pos K)).trans
      (Nat.le_add_left _ _)) tendsto_id
  have ht := ((ha.observed_limit K).comp he).add_const (vector a K r)
  rw [zero_add] at ht
  apply ht.congr'
  filter_upwards with i
  have hv : vector a K (r+i*modulus K) = vector a K r := by
    simpa using ((ha.vector_periodic K).nat_mul i) r
  simp only [Function.comp_apply,hv,sub_add_cancel]

/-- Precisely the vectors indexed by the positive divisors of the modulus
occur as joint subsequential limits. -/
theorem Local.observed_cluster (ha : Local a) (K : ℕ) (y : Fin (K+1) → ℝ) :
    MapClusterPt y atTop (observed a K) ↔
      ∃ d ∈ (modulus K).divisors, vector a K d = y := by
  constructor
  · intro hy
    let L := comap (observed a K) (𝓝 y) ⊓ (atTop : Filter ℕ)
    haveI : NeBot L := by
      simpa only [MapClusterPt,ClusterPt,← Filter.push_pull',map_neBot_iff,L] using hy
    have hf : Tendsto (observed a K) L (𝓝 y) := tendsto_comap.mono_left inf_le_left
    have hr : Tendsto (vector a K) L (𝓝 y) := by
      have ht := hf.sub ((ha.observed_limit K).mono_left (show L ≤ atTop from inf_le_right))
      simpa only [sub_zero,sub_sub_cancel] using ht
    have hc := ((modulus K).divisors.finite_toSet.image (vector a K)).isClosed
    apply hc.mem_of_tendsto hr
    exact Eventually.of_forall fun n =>
      ⟨n.gcd (modulus K), Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right _ _, (modulus_pos K).ne'⟩,
        (ha.vector_eq_iff K _ _).mpr (Nat.gcd_eq_left (Nat.gcd_dvd_right _ _))⟩
  · rintro ⟨d,_,rfl⟩
    have he : Tendsto (fun i : ℕ => d+i*modulus K) atTop atTop :=
      tendsto_atTop_mono (fun i => (Nat.le_mul_of_pos_right i (modulus_pos K)).trans
        (Nat.le_add_left _ _)) tendsto_id
    exact MapClusterPt.of_comp he (ha.observed_progression K d).mapClusterPt

end
end A002956.Power
