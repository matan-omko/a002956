import A002956.CircleEstimate

/-! Finite polar truncations of the reflected Euler product. No constant
depends implicitly on the degree, number of colours or truncation. -/
namespace A002956.Circle

open Filter Finset Complex
open scoped Topology
noncomputable section

/-- The first L terms of the g-coloured Euler product at exp(-z). -/
def polarCut (g L : ℕ) (z : ℂ) : ℂ :=
  ∑ j ∈ range L, (partitions g j : ℂ) * Complex.exp (-(j:ℂ) * z)

private theorem box_cut {g L N K : ℕ} (hn : L ≤ N) (hk : L ≤ K) (z : ℂ) :
    ∑ v ∈ univ.filter (fun v : Box g N K => boxMass v < L), wave z.re 0 (boxMass v) z.im
      = polarCut g L z := by
  have h : ∀ v ∈ univ.filter (fun v : Box g N K => boxMass v < L), boxMass v ∈ range L :=
    fun v hv => mem_range.mpr (mem_filter.mp hv).2
  rw [← sum_fiberwise_of_maps_to' h (fun j => wave z.re 0 j z.im), polarCut]
  refine sum_congr rfl fun j hj => ?_
  have hlt := mem_range.mp hj
  have e : (univ.filter (fun v : Box g N K => boxMass v < L)).filter
      (fun v => boxMass v = j) = univ.filter (fun v => boxMass v = j) := by
    ext v
    simp only [mem_filter,mem_univ,true_and]
    exact ⟨And.right,fun he => ⟨he ▸ hlt,he⟩⟩
  rw [e,sum_const,nsmul_eq_mul,← box_count g j N K (by omega) (by omega),
    Nat.card_eq_fintype_card,Fintype.card_subtype]
  simp only [wave, Nat.cast_zero,zero_sub,Complex.re_add_im]

private theorem box_mass_sum (g N K : ℕ) :
    ∑ v : Box g N K, Real.exp (-(boxMass v:ℝ)) = ‖truncKernel g 0 N K 1 0‖ := by
  have he (j : ℕ) : wave 1 0 j 0 = (Real.exp (-(j:ℝ)) : ℂ) := by
    simp [wave,Complex.ofReal_exp]
  rw [expand_partial]
  simp_rw [he]
  rw [← Complex.ofReal_sum,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg]
  exact sum_nonneg fun i _ => (Real.exp_pos _).le

private theorem box_tail {g L N K : ℕ} (hn : L ≤ N) (hk : L ≤ K)
    {z : ℂ} (hz : 1 ≤ z.re) :
    ‖truncKernel g 0 N K z.re z.im - polarCut g L z‖ ≤
      ‖truncKernel g 0 N K 1 0‖ * Real.exp (L*(1-z.re)) := by
  let f (v : Box g N K) := wave z.re 0 (boxMass v) z.im
  let p (v : Box g N K) := boxMass v < L
  rw [expand_partial,← box_cut (g:=g) hn hk,
    ← sum_filter_add_sum_filter_not univ p f,add_sub_cancel_left,← box_mass_sum, sum_mul]
  apply (norm_sum_le _ _).trans
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg (filter_subset (fun v : Box g N K => ¬p v) univ)
    (fun _ _ _ => by positivity))
  refine sum_le_sum fun v hv => ?_
  have hmass : (L:ℝ) ≤ boxMass v := by
    exact_mod_cast (le_of_not_gt (mem_filter.mp hv).2 : L ≤ boxMass v)
  rw [← Real.exp_add,show f v = Complex.exp (-(boxMass v:ℂ)*z) by simp [f,wave],
    Complex.norm_exp,Real.exp_le_exp]
  simp only [Complex.mul_re,Complex.neg_re,Complex.natCast_re,Complex.neg_im,
    Complex.natCast_im,neg_zero,zero_mul,sub_zero]
  nlinarith [mul_le_mul_of_nonneg_right hmass (sub_nonneg.mpr hz)]

private theorem box_limit (g N : ℕ) {z : ℂ} (hz : 0 < z.re) :
    Tendsto (fun K => truncKernel g 0 N K z.re z.im) atTop (𝓝 (partialP N z ^ g)) := by
  simpa only [geoTerm,Complex.re_add_im,Nat.cast_zero,zero_mul,Complex.exp_zero,
    one_mul,← Finset.prod_pow,partialP] using truncKernel_limit g 0 N hz z.im

private theorem partial_tail {g L N : ℕ} (hn : L ≤ N)
    {z : ℂ} (hz : 1 ≤ z.re) :
    ‖partialP N z ^ g - polarCut g L z‖ ≤
      ‖partialP N 1 ^ g‖ * Real.exp (L*(1-z.re)) := by
  have ht : 0 < z.re := by linarith
  refine le_of_tendsto_of_tendsto ((box_limit g N ht).sub_const _).norm
    ((box_limit g N (z:=1) (by simp)).norm.mul_const _) ?_
  filter_upwards [eventually_ge_atTop L] with K hK
  simpa only [Complex.one_re,Complex.one_im] using box_tail (g:=g) hn hK hz

theorem P_bound_three {z : ℂ} (hz : 1 ≤ z.re) : ‖P z‖ ≤ 3 := by
  have hx := norm_add_le (P z-1) 1
  rw [sub_add_cancel,norm_one] at hx
  linarith [decay_ratio hz,P_infty hz]

/-- Truncation at L costs 3^g exp(L) exp(-L Re z), uniformly in all three
parameters. This is sharp in the exponential coefficient of Re z. -/
theorem polar_tail (g L : ℕ) {z : ℂ} (hz : 1 ≤ z.re) :
    ‖P z ^ g - polarCut g L z‖ ≤ 3^g * Real.exp (L*(1-z.re)) := by
  have h : ‖P (1:ℂ)^g‖ ≤ (3:ℝ)^g := by
    rw [norm_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (P_bound_three (by simp)) _
  apply le_trans _ (mul_le_mul_of_nonneg_right h (Real.exp_pos _).le)
  have ht : 0 < z.re := by linarith
  refine le_of_tendsto_of_tendsto (((tendsto_partialP ht).pow g).sub_const _).norm
    (((tendsto_partialP (z:=1) (by simp)).pow g).norm.mul_const _) ?_
  filter_upwards [eventually_ge_atTop L] with N hN
  exact partial_tail hN hz

end
end A002956.Circle
