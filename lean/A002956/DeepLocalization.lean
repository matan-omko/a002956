import A002956.DeepTail
import A002956.DeepSieve
import A002956.DeepCount

namespace A002956.Deep
open Descent SieveRates Elementary Euler LiftedParts Filter Asymptotics Finset
noncomputable section

def remainder (L n : ℕ) :=
  (Near.failCount n (scrap n) (heights n) : ℝ) + omitted L (choiceM L) n +
    duplicateBound L n (4*k n^2) (k n^3) (k n^2) (radius n)

theorem remainder_rate (L : ℕ) : remainder L =O[atTop] err L :=
  (((failed_rate (L+1)).trans (z_err L)).add (omitted_rate L)).add
    ((duplicate_rate L (L+1)).trans (z_err L))

def exponent (n : ℕ) := cost (cutoff n) (rounds n)

theorem budget : ∀ᶠ n in atTop, Budget n (exponent n) :=
  (parameters (β:=1/2-3/128) (by norm_num) (by norm_num)).mono fun _ h => h.2

/-- Exponential reserve after descent, with any polynomial penalty d. -/
theorem shrink_with_reserve {n j e d : ℕ} {u : ℝ} (hn : 2 ≤ n) (hj : j ≤ n/2)
    (hb : Budget n e) (hu : u + ((d:ℝ)-4) * Real.log n ≤ c/40 * Real.sqrt n) :
    Real.exp u * ((n:ℝ)^e * Z j) < Z n / (n:ℝ)^d := by
  have np : (0:ℝ)<n := by exact_mod_cast (by omega : 0<n)
  have jt : 2*(j:ℝ)≤n := by exact_mod_cast (show 2*j≤n by omega)
  have hsq : Real.sqrt j < 29/40 * Real.sqrt n := by
    nlinarith [Real.sq_sqrt np.le,Real.sq_sqrt (Nat.cast_nonneg j),
      Real.sqrt_nonneg (n:ℝ),Real.sqrt_nonneg (j:ℝ)]
  rw [lt_div_iff₀ (by positivity),mul_assoc,mul_right_comm ((n:ℝ)^e),← pow_add,Z,Z]
  have he : (n:ℝ)^(e+d) = Real.exp (((e:ℝ)+d)*Real.log n) := by
    rw [← Nat.cast_add,Real.exp_nat_mul,Real.exp_log np]
  rw [he,← Real.exp_add,← Real.exp_add,Real.exp_lt_exp]
  unfold Budget at hb
  linarith [mul_lt_mul_of_pos_left hsq c_pos]

/-- The slack in sqrt(1/2) < 3/4 pays for every fixed polynomial. -/
theorem subgroup {C : ℝ} (hc : 0≤C) (ih : ∀ n, actual n ≤ C*Z n) (d : ℕ) :
    (fun n : ℕ => (n:ℝ)^exponent n * previous n) =O[atTop] (fun n : ℕ => Z n/(n:ℝ)^d) := by
  have cc := c_pos
  apply isBigO_iff.mpr
  refine ⟨C,?_⟩
  filter_upwards [budget,eventually_ge_atTop (2:ℕ),
    log_gap (by norm_num : (0:ℝ)<1/2) (show 0<c/40/((d:ℝ)+1) by positivity)] with n hb hn hl
  obtain ⟨j,hj,eq⟩ := exists_mem_eq_sup (range (n/2+1)) (by simp) a
  have hs := mem_range.mp hj
  have hz := zpos n
  rw [previous,eq,Real.norm_of_nonneg (by positivity),Real.norm_of_nonneg (by positivity)]
  apply (mul_le_mul_of_nonneg_left (ih j) (by positivity : 0≤(n:ℝ)^exponent n)).trans
  rw [mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ hc
  rw [← Real.sqrt_eq_rpow,div_mul_eq_mul_div,le_div_iff₀ (by positivity)] at hl
  have hp := Real.log_nonneg (show (1:ℝ)≤n by exact_mod_cast (show 1≤n by omega))
  simpa only [Real.exp_zero,one_mul] using
    (shrink_with_reserve (u:=0) (d:=d) hn (show j ≤ n/2 by omega) hb (by linarith)).le

theorem coarse : localSum 1 =O[atTop] Z := by
  have e : localSum 1 = defectTerm 1 0 := by
    funext n
    have he : kept 1 1 = {0} := by decide
    simp [localSum,localRow,he,defectTerm]
  rw [e]
  exact term_scale Circle.truncation (by decide) _

theorem coarse_err : err 1 =O[atTop] Z := by
  obtain ⟨_,U,_,_,hu⟩ := ordinary Circle.truncation
  apply isBigO_iff.mpr
  refine ⟨U,?_⟩
  filter_upwards [hu,eventually_ge_atTop (1:ℕ)] with n h hn
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hp : 1 ≤ (n:ℝ)^(((1:ℕ):ℝ)/4) := Real.one_le_rpow hn' (by norm_num)
  rw [err,Real.norm_of_nonneg (by unfold scale; positivity),Real.norm_of_nonneg (zpos n).le]
  apply (mul_le_of_le_one_right (show 0 ≤ scale n by unfold scale; positivity)
    (div_le_self (by norm_num) hp)).trans
  apply le_trans _ h.2
  rw [mul_comm (partitionPart 1 n)]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.totient_le n) (Nat.cast_nonneg _)

end
end A002956.Deep

namespace A002956.Deep
open Descent Filter Asymptotics

theorem global_bound : ∃ C : ℝ, 0≤C ∧ ∀ n, actual n ≤ C*Z n := by
  apply induction_bound (coarse.add ((remainder_rate 1).trans coarse_err)) budget
  filter_upwards [discrepancy 1 (by decide) (choiceM 1)] with n h
  change actual n ≤ localSum 1 n + remainder 1 n + (n:ℝ)^exponent n * previous n
  change |actual n - localSum 1 n| ≤ remainder 1 n + (n:ℝ)^exponent n * previous n at h
  linarith [le_abs_self (actual n - localSum 1 n)]

/-- Bootstrapping uses only the cheapest cutoff L=1. -/
theorem localization (L : ℕ) (hL : 0<L) :
    (fun n => actual n - localSum L n) =O[atTop] err L := by
  obtain ⟨C,hc,h⟩ := global_bound
  apply IsBigO.trans _ ((remainder_rate L).add ((subgroup hc h (L+1)).trans (z_err L)))
  apply isBigO_iff.mpr
  refine ⟨1,?_⟩
  filter_upwards [discrepancy L hL (choiceM L)] with n hn
  rw [one_mul,Real.norm_eq_abs,Real.norm_eq_abs]
  exact hn.trans (le_abs_self _)

end A002956.Deep
