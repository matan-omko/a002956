import A002956.PowerMain
import A002956.LeadingResult

/-!
# Simultaneous approximation at increasing depth

Every fixed depth eventually attains the slightly weakened bound x^k,
where x = n^(-1/4).  Taking the largest initial interval of depths on
which these estimates hold throughout the remaining tail yields one
nondecreasing divergent cutoff.  This existence argument gives no
computable threshold for advancing to the next depth.
-/

namespace A002956.Diagonal
open Filter Topology Asymptotics Power
noncomputable section

/-- The partition, elementary, and periodic approximations at depth k. -/
def partition (k : ℕ) := Deep.series (k+1) partitionPart
def elementary (k : ℕ) := Deep.series (k+1) (Deep.elementary (k+1))
def periodic (c : ℕ → ℕ → ℝ) (k n : ℕ) := Leading.main n * trunc c k n

def Accurate (c : ℕ → ℕ → ℝ) (k n : ℕ) : Prop :=
  relError (partition k) n ≤ x n ^ k ∧
  relError (elementary k) n ≤ x n ^ k ∧
  relError (periodic c k) n ≤ x n ^ k

private theorem main_pos {n : ℕ} (hn : 0 < n) : 0 < Leading.main n := by
  have hp := Nat.totient_pos.mpr hn
  unfold Leading.main
  positivity

private theorem relative {f : ℕ → ℝ} {k : ℕ}
    (h : (fun n => normalized n - f n / Leading.main n) =o[atTop] (fun n => x n ^ k)) :
    ∀ᶠ n in atTop, relError f n ≤ x n ^ k := by
  filter_upwards [eventually_gt_atTop (0:ℕ), h.bound (show (0:ℝ)<1/2 by norm_num),
    (leading_of_truncation Circle.truncation).eventually
      (lt_mem_nhds (show (1:ℝ)/2 < 1 by norm_num))] with n hn he hl
  have ha : 0 < actual n := Nat.cast_pos.mpr (a_pos hn)
  have hm := main_pos hn
  have hx : 0 ≤ x n ^ k := by unfold x; positivity
  change 1/2 < actual n / Leading.main n at hl
  rw [normalized, ←sub_div, norm_div, Real.norm_eq_abs (actual n - f n),
    Real.norm_of_nonneg hm.le, Real.norm_of_nonneg hx] at he
  rw [relError, div_le_iff₀ ha]
  calc
    _ ≤ 1/2 * x n ^ k * Leading.main n := (div_le_iff₀ hm).mp he
    _ = x n ^ k * (1/2 * Leading.main n) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left ((lt_div_iff₀ hm).mp hl).le hx

theorem fixed {c : ℕ → ℕ → ℝ} (hc : Good normalized c) (k : ℕ) :
    ∀ᶠ n in atTop, Accurate c k n := by
  have hp := relative ((normalized_series k).trans_isLittleO (next_power_small k))
  have he := relative ((normalized_elementary k).trans_isLittleO (next_power_small k))
  have ht : ∀ᶠ n in atTop, relError (periodic c k) n ≤ x n ^ k := by
    apply relative
    apply (hc.little k).congr'
    · filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
      rw [periodic, mul_div_cancel_left₀ _ (main_pos hn).ne']
    · rfl
  exact hp.and (he.and ht)

/-- A common cutoff, bounded above by any prescribed divergent sequence,
even when that sequence oscillates. -/
theorem uniform {c : ℕ → ℕ → ℝ} (hc : Good normalized c)
    {cap : ℕ → ℕ} (hcap : Tendsto cap atTop atTop) :
    ∃ K : ℕ → ℕ, Monotone K ∧ Tendsto K atTop atTop ∧
      (∀ n, K n ≤ cap n) ∧ ∀ᶠ n in atTop, ∀ j ≤ K n, Accurate c j n := by
  classical
  let P (n k : ℕ) := ∀ m ≥ n, k ≤ cap m ∧ ∀ j ≤ k, Accurate c j m
  have hm {n m : ℕ} (hnm : n ≤ m) (k : ℕ) (h : P n k) : P m k :=
    fun i hi => h i (hnm.trans hi)
  have hp (k : ℕ) : ∀ᶠ n in atTop, P n k := by
    have hh : ∀ᶠ m in atTop, ∀ j ∈ Finset.range (k+1), Accurate c j m :=
      (Finset.eventually_all _).mpr fun j _ => fixed hc j
    obtain ⟨N,hN⟩ := eventually_atTop.mp ((tendsto_atTop.mp hcap k).and hh)
    filter_upwards [eventually_ge_atTop N] with n hn
    intro m hmn
    obtain ⟨h₁,h₂⟩ := hN m (hn.trans hmn)
    exact ⟨h₁,fun j hj => h₂ j (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))⟩
  let K (n : ℕ) := Nat.findGreatest (P n) n
  refine ⟨K, fun _ _ h => Nat.findGreatest_mono (hm h) h, tendsto_atTop.mpr ?_, ?_, ?_⟩
  · intro k
    filter_upwards [hp k, eventually_ge_atTop k] with n hn hkn
    exact Nat.le_findGreatest hkn hn
  · intro n
    by_contra! h
    have hpos : K n ≠ 0 := ((Nat.zero_le _).trans_lt h).ne'
    have hk : P n (K n) := Nat.findGreatest_of_ne_zero (P := P n) (n := n) rfl hpos
    exact (not_le.mpr h) (hk n le_rfl).1
  · filter_upwards [hp 0] with n hn
    exact (Nat.findGreatest_spec (Nat.zero_le n) hn n le_rfl).2

/-- A relative error smaller than every fixed inverse power. -/
def Superalgebraic (f : ℕ → ℝ) : Prop :=
  ∀ α : ℝ, relError f =o[atTop] (fun n : ℕ => 1 / (n:ℝ)^α)

private theorem super_of_bound {f : ℕ → ℝ} {J : ℕ → ℕ} (hJ : Tendsto J atTop atTop)
    (h : ∀ᶠ n in atTop, relError f n ≤ x n ^ J n) : Superalgebraic f := by
  intro α
  obtain ⟨k,hk⟩ := exists_nat_gt (4*α)
  have he : relError f =O[atTop] (fun n => x n ^ (k+1)) := by
    refine isBigO_iff.mpr ⟨1,?_⟩
    filter_upwards [h, tendsto_atTop.mp hJ (k+1), eventually_ge_atTop (1:ℕ)] with n hn hj h1
    have h1' : (1:ℝ) ≤ n := by exact_mod_cast h1
    have hx : 0 ≤ x n := by unfold x; positivity
    have hx' : x n ≤ 1 := one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 1)
      (Real.one_le_rpow h1' (by norm_num : (0:ℝ) ≤ 1/4)) |>.trans (by norm_num)
    rw [one_mul, Real.norm_of_nonneg (show 0 ≤ relError f n by unfold relError actual; positivity),
      Real.norm_of_nonneg (pow_nonneg hx _)]
    exact hn.trans (pow_le_pow_of_le_one hx hx' hj)
  apply (he.trans_isLittleO (next_power_small k)).trans_isBigO
  refine isBigO_iff.mpr ⟨1,?_⟩
  filter_upwards [eventually_ge_atTop (1:ℕ)] with n hn
  have h1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hp : (0:ℝ) < n := lt_of_lt_of_le zero_lt_one h1
  rw [one_mul, x_pow, Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
  exact one_div_le_one_div_of_le (by positivity) (Real.rpow_le_rpow_of_exponent_le h1 (by linarith))

def Simultaneous (c : ℕ → ℕ → ℝ) (J : ℕ → ℕ) : Prop :=
  Superalgebraic (fun n => partition (J n) n) ∧
  Superalgebraic (fun n => elementary (J n) n) ∧
  Superalgebraic (fun n => periodic c (J n) n)

/-- Every divergent schedule below the common cutoff works, including
the cutoff itself. All three estimates use relative error against a(n). -/
theorem simultaneous {c : ℕ → ℕ → ℝ} (hc : Good normalized c)
    {cap : ℕ → ℕ} (hcap : Tendsto cap atTop atTop) :
    ∃ K : ℕ → ℕ, Monotone K ∧ Tendsto K atTop atTop ∧
      (∀ n, K n ≤ cap n) ∧
      (∀ᶠ n in atTop, ∀ j ≤ K n, Accurate c j n) ∧
      ∀ J : ℕ → ℕ, Tendsto J atTop atTop → J ≤ᶠ[atTop] K → Simultaneous c J := by
  obtain ⟨K,hm,ht,hb,hu⟩ := uniform hc hcap
  refine ⟨K,hm,ht,hb,hu,?_⟩
  intro J hJ hj
  have h : ∀ᶠ n in atTop, Accurate c (J n) n := by
    filter_upwards [hu,hj] with n ha hn
    exact ha _ hn
  exact ⟨super_of_bound hJ (h.mono fun _ hn => hn.1),
    super_of_bound hJ (h.mono fun _ hn => hn.2.1),
    super_of_bound hJ (h.mono fun _ hn => hn.2.2)⟩

/-- Unconditional existence for the periodic expansion and both row sums. -/
theorem exists_diagonal {cap : ℕ → ℕ} (hcap : Tendsto cap atTop atTop) :
    ∃ (a : ℕ → ℕ → ℝ) (K : ℕ → ℕ), Local a ∧ Monotone K ∧ Tendsto K atTop atTop ∧
      (∀ n, K n ≤ cap n) ∧ Simultaneous (C a) K := by
  obtain ⟨a,ha⟩ := exists_local
  obtain ⟨K,hm,ht,hb,_,hs⟩ := simultaneous ha.good hcap
  exact ⟨a,K,ha,hm,ht,hb,hs K ht (Eventually.of_forall fun _ => le_rfl)⟩

end
end A002956.Diagonal
