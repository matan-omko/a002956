import Mathlib

/-! The arithmetic cost of the leading positive secondary term.
The minimum is taken over all divisors up to the square root,
including the bounded ones. No spectral cutoff occurs in D. -/
open Real Filter Finset
noncomputable section
namespace A002956.ArithmeticLaw

def cost (n g : ℕ) : ℝ :=
  (g:ℝ)/2 * log (√24 * √(n:ℝ) / g) + 24 * (π / √6) * √(n:ℝ) / g

def small (n : ℕ) := n.divisors.filter fun g : ℕ => (g:ℝ) ≤ √(n:ℝ)

def D (n : ℕ) : ℝ :=
  if h : (small n).Nonempty then (small n).inf' h (cost n) else 0

theorem mem_small {n g : ℕ} (hn : 0 < n) :
    g ∈ small n ↔ g ∣ n ∧ (g:ℝ) ≤ √(n:ℝ) := by
  simp [small, Nat.mem_divisors, hn.ne']

theorem small_nonempty {n : ℕ} (hn : 0 < n) : (small n).Nonempty := by
  refine ⟨1, (mem_small hn).mpr ⟨one_dvd _, ?_⟩⟩
  rw [Nat.cast_one, Real.le_sqrt (by norm_num) (by positivity), one_pow]
  exact_mod_cast hn

theorem small_pos {n g : ℕ} (hg : g ∈ small n) : 0 < g :=
  Nat.pos_of_mem_divisors (mem_filter.mp hg).1

theorem D_le {n g : ℕ} (hg : g ∈ small n) : D n ≤ cost n g := by
  rw [D, dif_pos (show (small n).Nonempty from ⟨g,hg⟩)]
  exact Finset.inf'_le _ hg

theorem D_eq {n : ℕ} (hn : 0 < n) : ∃ g ∈ small n, D n = cost n g := by
  rw [D, dif_pos (small_nonempty hn)]
  exact Finset.exists_mem_eq_inf' (small_nonempty hn) _

def slope : ℝ := log (√24) / 2

def pole : ℝ := 24 * (π / √6)

theorem slope_pos : 0 < slope := by
  have h : (1:ℝ) < √24 := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  exact div_pos (Real.log_pos h) (by norm_num)

theorem pole_pos : 0 < pole := by unfold pole; positivity

theorem cost_lower {n g : ℕ} (hg : g ∈ small n) :
    slope * g + pole * √(n:ℝ) / g ≤ cost n g := by
  have hp : 0 < (g:ℝ) := by exact_mod_cast small_pos hg
  have ht := (mem_filter.mp hg).2
  have hb : √24 ≤ √24 * √(n:ℝ) / g :=
    (le_div_iff₀ hp).mpr (mul_le_mul_of_nonneg_left ht (by positivity))
  unfold cost pole slope
  refine add_le_add ?_ le_rfl
  rw [show log (√24) / 2 * (g:ℝ) = (g:ℝ) / 2 * log (√24) by ring]
  exact mul_le_mul_of_nonneg_left (Real.log_le_log (by positivity) hb) (by positivity)

theorem slope_le_cost {n g : ℕ} (hg : g ∈ small n) :
    slope * g ≤ cost n g := by
  have := pole_pos
  exact (le_add_of_nonneg_right (by positivity)).trans (cost_lower hg)

theorem pole_le_cost {n g : ℕ} (hg : g ∈ small n) :
    pole * √(n:ℝ) / g ≤ cost n g := by
  have := slope_pos
  exact (le_add_of_nonneg_left (by positivity)).trans (cost_lower hg)

theorem edge_bound {n g : ℕ} (hg : g ∈ small n) {G δ : ℝ} (_hG : 0 < G)
    (h : (g:ℝ) ≤ G ∨ δ * √(n:ℝ) ≤ g) :
    min (pole / G) (slope * δ) * √(n:ℝ) ≤ cost n g := by
  rcases h with h|h
  · have hp : 0 < (g:ℝ) := by exact_mod_cast small_pos hg
    have := pole_pos
    apply (mul_le_mul_of_nonneg_right (min_le_left _ _) (Real.sqrt_nonneg _)).trans
    rw [div_mul_eq_mul_div₀]
    exact (div_le_div_of_nonneg_left (by positivity) hp h).trans (pole_le_cost hg)
  · apply (mul_le_mul_of_nonneg_right (min_le_right _ _) (Real.sqrt_nonneg _)).trans
    rw [mul_assoc]
    exact (mul_le_mul_of_nonneg_left h slope_pos.le).trans (slope_le_cost hg)

theorem edge_cost {G δ : ℝ} (hG : 0 < G) (hδ : 0 < δ) :
    ∃ c : ℝ, 0 < c ∧ ∀ n g : ℕ, g ∈ small n →
      ((g:ℝ) < G ∨ δ * √(n:ℝ) < g) → c * √(n:ℝ) ≤ cost n g := by
  refine ⟨_, lt_min (div_pos pole_pos hG) (mul_pos slope_pos hδ), ?_⟩
  exact fun _ _ hg h => edge_bound hg hG (h.imp le_of_lt le_of_lt)

theorem D_lower {n : ℕ} (hn : 0 < n) :
    min pole slope * √(√(n:ℝ)) ≤ D n := by
  obtain ⟨g,hg,he⟩ := D_eq hn
  rw [he]
  rcases le_total (g:ℝ) (√(√(n:ℝ))) with h|h
  · have hp : 0 < (g:ℝ) := by exact_mod_cast small_pos hg
    apply (mul_le_mul_of_nonneg_right (min_le_left _ _) (Real.sqrt_nonneg _)).trans
    apply le_trans _ (pole_le_cost hg)
    rw [le_div_iff₀ hp, mul_assoc]
    apply mul_le_mul_of_nonneg_left _ pole_pos.le
    exact (mul_le_mul_of_nonneg_left h (Real.sqrt_nonneg _)).trans_eq
      (Real.mul_self_sqrt (Real.sqrt_nonneg _))
  · exact (mul_le_mul (min_le_right _ _) h (by positivity) slope_pos.le).trans (slope_le_cost hg)

theorem D_pos {n : ℕ} (hn : 0 < n) : 0 < D n :=
  lt_of_lt_of_le (mul_pos (lt_min pole_pos slope_pos) (by positivity)) (D_lower hn)

private theorem sqrt_at_top : Tendsto Real.sqrt atTop atTop := by
  apply tendsto_atTop.2
  intro b
  exact (eventually_ge_atTop (b^2)).mono fun _ h => Real.le_sqrt_of_sq_le h

theorem root4_tendsto : Tendsto (fun n : ℕ => √(√(n:ℝ))) atTop atTop :=
  sqrt_at_top.comp (sqrt_at_top.comp tendsto_natCast_atTop_atTop)

theorem D_tendsto : Tendsto D atTop atTop := by
  have h := lt_min pole_pos slope_pos
  apply tendsto_atTop.2
  intro b
  filter_upwards [eventually_gt_atTop 0,
    root4_tendsto.eventually (eventually_ge_atTop (b / min pole slope))] with n hn hb
  exact ((div_le_iff₀' h).mp hb).trans (D_lower hn)

theorem log_le_D {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, log (n:ℝ) ≤ ε * D n := by
  have hp := mul_pos he (lt_min pole_pos slope_pos)
  have ht : Tendsto (fun n : ℕ => √(√(√(n:ℝ)))) atTop atTop :=
    sqrt_at_top.comp root4_tendsto
  filter_upwards [eventually_gt_atTop 0,
    ht.eventually (eventually_ge_atTop (8 / (ε * min pole slope)))] with n hn hb
  let y := √(√(√(n:ℝ)))
  have hy : 0 < y := by unfold y; positivity
  have ys : y^2 = √(√(n:ℝ)) := Real.sq_sqrt (by positivity)
  have ye : y^8 = (n:ℝ) := by
    rw [show 8=2*2*2 by norm_num, pow_mul, pow_mul, ys,
      Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
  have h8 : 8 ≤ ε * min pole slope * y := (div_le_iff₀' hp).mp hb
  calc
    log (n:ℝ) = 8 * log y := by rw [← ye, Real.log_pow]; norm_num
    _ ≤ 8 * y := by linarith [Real.log_le_sub_one_of_pos hy]
    _ ≤ ε * min pole slope * y * y := mul_le_mul_of_nonneg_right h8 hy.le
    _ = ε * (min pole slope * √(√(n:ℝ))) := by rw [← ys]; ring
    _ ≤ ε * D n := mul_le_mul_of_nonneg_left (D_lower hn) he.le

end A002956.ArithmeticLaw
