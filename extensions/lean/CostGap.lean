import DivisorCost
import DivisorGap

/-! A two-sided arithmetic test for the leading secondary cost.
The constants and the comparison are uniform in the integer input. -/
open Real Filter Finset
open scoped Topology
noncomputable section
namespace A002956.ArithmeticLaw

theorem cost_of_gap {B n : ℕ} (hB : 0 < B) (hn : 0 < n) (hg : Gap B n) :
    min (pole / B) (slope * (1 / (B:ℝ))) * √(n:ℝ) ≤ D n := by
  obtain ⟨g,hg',he⟩ := D_eq hn
  have hbp : 0 < (B:ℝ) := by exact_mod_cast hB
  rw [he]
  apply edge_bound hg' hbp
  rcases hg g ((mem_small hn).mp hg').1 with h|h
  · left; exact_mod_cast h
  · right
    rw [div_mul_eq_mul_div₀, one_mul, div_le_iff₀' hbp]
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity, ?_⟩
    rw [mul_pow]
    exact_mod_cast h

/-- A common threshold suffices for the two ways a divisor can be intermediate. -/
private theorem interior_cost {c : ℝ} (hc : 0 < c) {g n : ℕ}
    (hg : 0 < g) (hn : 0 < n)
    (h₁ : 2 * pole < c * g)
    (h₂ : 4 * √24 * g < c^2 * √(n:ℝ)) :
    cost n g < c * √(n:ℝ) := by
  let r := √(n:ℝ)
  let u := √24 * r / g
  have hr : 0 < r := by unfold r; positivity
  have hgp : 0 < (g:ℝ) := by exact_mod_cast hg
  have hu : 0 < u := by unfold u; positivity
  have hlog : log u / 2 ≤ √u := by
    rw [← Real.log_sqrt hu.le]
    linarith [Real.log_le_sub_one_of_pos (Real.sqrt_pos.2 hu)]
  have ht : (g:ℝ) * √u < c * r / 2 := by
    apply lt_of_pow_lt_pow_left₀ 2 (by positivity)
    rw [mul_pow, Real.sq_sqrt hu.le]
    have he : (g:ℝ)^2 * u = (g:ℝ)*√24*r := by unfold u; field_simp; ring
    rw [he]
    have hh : 4 * √24 * g < c^2 * r := h₂
    nlinarith [mul_lt_mul_of_pos_right hh hr]
  have hα : (g:ℝ)/2 * log u < c * r / 2 := by
    rw [show (g:ℝ)/2 * log u = g * (log u / 2) by ring]
    exact (mul_le_mul_of_nonneg_left hlog hgp.le).trans_lt ht
  have hβ : pole * r / g < c * r / 2 := by
    apply (div_lt_iff₀ hgp).mpr
    linarith [mul_lt_mul_of_pos_right h₁ hr]
  change (g:ℝ)/2 * log u + pole * r / g < c * r
  linarith

theorem cost_of_not_gap {c : ℝ} (hc : 0 < c) :
    ∃ B : ℕ, 0 < B ∧ ∀ n : ℕ, 0 < n → ¬ Gap B n → D n < c * √(n:ℝ) := by
  obtain ⟨B,hB⟩ := exists_nat_gt (max 1 (max (2*pole/c) (4*√24/c^2)))
  obtain ⟨h1,h2,h3⟩ := (max_lt_iff.mp hB).imp_right max_lt_iff.mp
  have hbp : 0 < B := by exact_mod_cast (zero_lt_one.trans h1)
  refine ⟨B,hbp,?_⟩
  intro n hn h
  unfold Gap at h
  push_neg at h
  obtain ⟨g,hgn,hg,hng⟩ := h
  have hgp : 0 < g := hbp.trans hg
  have hgp' : 0 < (g:ℝ) := by exact_mod_cast hgp
  have hs : (B:ℝ) * g < √(n:ℝ) := by
    apply (Real.lt_sqrt (by positivity)).mpr
    rw [mul_pow]
    exact_mod_cast hng
  have hm : g ∈ small n := (mem_small hn).mpr ⟨hgn, by
    exact le_trans (le_mul_of_one_le_left hgp'.le h1.le) hs.le⟩
  apply (D_le hm).trans_lt
  apply interior_cost hc hgp hn
  · exact (div_lt_iff₀' hc).mp (h2.trans (by exact_mod_cast hg))
  · have t := mul_lt_mul_of_pos_right ((div_lt_iff₀' (sq_pos_of_pos hc)).mp h3) hgp'
    rw [mul_assoc (c^2)] at t
    exact t.trans (mul_lt_mul_of_pos_left hs (sq_pos_of_pos hc))

theorem gap_cost_iff {α : Type*} {l : Filter α} {n : α → ℕ}
    (hn : ∀ᶠ i in l, 0 < n i) :
    (∃ B : ℕ, 0 < B ∧ ∀ᶠ i in l, Gap B (n i)) ↔
      (∃ c : ℝ, 0 < c ∧ ∀ᶠ i in l, c * √(n i : ℝ) ≤ D (n i)) := by
  constructor
  · rintro ⟨B,hB,h⟩
    have hbp : 0 < (B:ℝ) := by exact_mod_cast hB
    refine ⟨_, lt_min (div_pos pole_pos hbp) (mul_pos slope_pos (by positivity : 0 < 1/(B:ℝ))), ?_⟩
    filter_upwards [hn,h] with i hi hg using cost_of_gap hB hi hg
  · rintro ⟨c,hc,h⟩
    obtain ⟨B,hB,hb⟩ := cost_of_not_gap hc
    refine ⟨B,hB,?_⟩
    filter_upwards [hn,h] with i hi hg using by_contra fun h' => not_lt_of_ge hg (hb (n i) hi h')

theorem escape_iff {α : Type*} {l : Filter α} {n : α → ℕ}
    (hn : ∀ᶠ i in l, 0 < n i) :
    Tendsto (fun i => D (n i) / √(n i : ℝ)) l (𝓝 0) ↔
      ∀ B : ℕ, 0 < B → ∀ᶠ i in l, ¬ Gap B (n i) := by
  constructor
  · intro h B hB
    have hbp : 0 < (B:ℝ) := by exact_mod_cast hB
    have hc := lt_min (div_pos pole_pos hbp) (mul_pos slope_pos (by positivity : 0 < 1/(B:ℝ)))
    filter_upwards [hn,h.eventually (gt_mem_nhds hc)] with i hi hh
    intro hg
    exact not_lt_of_ge (cost_of_gap hB hi hg) ((div_lt_iff₀ (by positivity : 0 < √(n i : ℝ))).mp hh)
  · intro h
    apply Metric.tendsto_nhds.mpr
    intro ε he
    obtain ⟨B,hB,hb⟩ := cost_of_not_gap he
    filter_upwards [hn,h B hB] with i hi hg
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg (D_pos hi).le (Real.sqrt_nonneg _))]
    exact (div_lt_iff₀ (by positivity)).mpr (hb _ hi hg)

end A002956.ArithmeticLaw
