import RawContributions
import EffectiveDivisor

/-! # A single row estimate supplies the arithmetic and worst-case laws -/
noncomputable section
namespace A002956.ArithmeticLaw
open Filter Real Finset
open scoped Topology

private theorem log_five : ∀ᶠ x : ℝ in atTop, log x ^ 5 ≤ 1 / √2 * √x := by
  have h := (isLittleO_log_rpow_rpow_atTop ((5:ℕ):ℝ)
    (by norm_num : (0:ℝ) < 1/2)).tendsto_div_nhds_zero
  filter_upwards [h.eventually (gt_mem_nhds (by positivity : (0:ℝ) < 1/√2)),
    eventually_gt_atTop 0] with x hx hx0
  simp only [rpow_natCast, ← sqrt_eq_rpow] at hx
  exact ((div_lt_iff₀ (by positivity : 0 < √x)).mp hx).le

private theorem compare_error {n g : ℕ} (hn : 0 < n) (hg : g ∈ small n)
    (ht : log (2*(g:ℝ)) ^ 5 ≤ 1 / √2 * √(2*(g:ℝ))) :
    rowLoss n g ≤ 2 * uncertainty n g := by
  rw [sqrt_mul (by norm_num : (0:ℝ) ≤ 2), ← mul_assoc,
    one_div, inv_mul_cancel₀ (by positivity : (√2:ℝ) ≠ 0), one_mul] at ht
  have h1 := (mul_le_mul_of_nonneg_left ht (sqrt_nonneg _)).trans_eq
    (mul_self_sqrt (Nat.cast_nonneg g))
  have h2 : (g:ℝ)^2 / √(n:ℝ) ≤ g := by
    rw [div_le_iff₀ (by positivity),sq]
    exact mul_le_mul_of_nonneg_left (mem_filter.mp hg).2 (Nat.cast_nonneg g)
  have h3 := log_nonneg (by exact_mod_cast hn : (1:ℝ) ≤ n)
  have h4 : 0 ≤ √(n:ℝ) / (g:ℝ)^2 := by positivity
  unfold rowLoss uncertainty
  rw [Real.log_sqrt (by positivity)]
  linarith only [h1,h2,h3,h4]

/-- The bounds used for the effective logarithmic remainder suffice for
the uniform supremum as well. Only the fixed band needs to be reduced. -/
theorem FineRows.rawRows {a : ℕ → ℕ → ℝ} {K : ℝ} (h : FineRows a K) : RawRows a := by
  obtain ⟨G,δ,hG,hδ,rows⟩ := h.estimates
  obtain ⟨B,hB⟩ := eventually_atTop.1 log_five
  let L := 2*K+1
  let T := max G (max (B/2) (4*L/pole))
  let u := min δ (1 / exp (8*L))
  have hk := h.nonneg
  have hL : 0 < L := by unfold L; linarith
  have hT : 0 < T := hG.trans_le (le_max_left _ _)
  have hu : 0 < u := lt_min hδ (by positivity)
  have ht : 4*L ≤ pole*T := (div_le_iff₀' pole_pos).mp
    ((le_max_right _ _).trans (le_max_right _ _))
  have hu' : u * exp (8*L) ≤ 1 := (le_div_iff₀ (exp_pos _)).mp (min_le_right _ _)
  obtain ⟨b,hb,hedge⟩ := edge_cost hT hu
  refine ⟨L,T,u,b/2,hL,hT,hu,by positivity,hu',ht,?_⟩
  filter_upwards [rows,eventually_gt_atTop 0] with n hr hn
  intro g hg
  obtain ⟨h0,ha,hs⟩ := hr g hg
  refine ⟨h0, ?_, ?_⟩
  · rintro ⟨hgT,hgu⟩
    have hgG := (le_max_left G _).trans hgT
    have hgd := hgu.trans (mul_le_mul_of_nonneg_right (min_le_left δ _) (sqrt_nonneg _))
    obtain ⟨hap,he⟩ := hs hgG hgd
    have hgB : B/2 ≤ (g:ℝ) := (le_max_left _ _).trans ((le_max_right _ _).trans hgT)
    have hsmall := compare_error hn hg (hB (2*(g:ℝ)) (by linarith only [hgB]))
    have hnn : 0 ≤ uncertainty n g := by
      have hlog := log_nonneg (by exact_mod_cast hn : (1:ℝ) ≤ n)
      unfold uncertainty
      positivity
    have hc : K * rowLoss n g ≤ L * uncertainty n g := by
      unfold L
      linarith only [mul_le_mul_of_nonneg_left hsmall hk,hnn]
    obtain ⟨hlo,hhi⟩ := abs_le.mp (he.trans hc)
    exact ⟨(le_log_iff_exp_le hap).mp (by linarith only [hlo]),
      (log_le_iff_le_exp hap).mp (by linarith only [hhi])⟩
  · intro hbad
    exact ha.trans (exp_le_exp.mpr (by linarith only [hedge n g hg hbad]))

end A002956.ArithmeticLaw
