import A002956.CircleProd

namespace A002956.Circle
open Filter Topology Finset
noncomputable section

theorem decay_ratio {x : ℝ} (hx : 1 ≤ x) : Real.exp (-x) ≤ 2/5 := by
  have h := Real.sum_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ 1) 3
  norm_num [sum_range_succ, Nat.factorial] at h
  rw [Real.exp_neg,inv_le_iff_one_le_mul₀ (Real.exp_pos _)]
  nlinarith [Real.exp_le_exp.mpr hx]

theorem logD_bound {z : ℂ} (hz : 1 ≤ z.re) :
    ‖logD z‖ ≤ 5/2 * Real.exp (-z.re) := by
  let r := Real.exp (-z.re)
  have hr : 0 < r := Real.exp_pos _
  have hs : r ≤ 2/5 := decay_ratio hz
  have ht : r < 1 := by linarith
  have hd := (summable_logD (show 0 < z.re by linarith)).norm
  have hg := (hasSum_geometric_of_lt_one hr.le ht).mul_left (3/2*r)
  refine (norm_tsum_le_tsum_norm hd).trans ?_
  refine (hd.tsum_le_tsum (g:=fun j : ℕ => 3/2*r*r^j) ?_ hg.summable).trans ?_
  · intro j
    have he : ‖-Complex.exp (-((j:ℂ)+1) * z)‖ = r*r^j := by
      rw [norm_neg,norm_euler_term]
    have hb : ‖-Complex.exp (-((j:ℂ)+1) * z)‖ ≤ 1/2 :=
      he.le.trans ((mul_le_of_le_one_right hr.le (pow_le_one₀ hr.le ht.le)).trans
        (by linarith))
    dsimp only
    rw [sub_eq_add_neg,mul_assoc,←he]
    exact Complex.norm_log_one_add_half_le_self hb
  · rw [hg.tsum_eq,← div_eq_mul_inv,div_le_iff₀ (sub_pos.mpr ht)]
    change _ ≤ 5/2*r*(1-r)
    nlinarith [mul_le_mul_of_nonneg_left hs hr.le]

theorem P_infty {z : ℂ} (hz : 1 ≤ z.re) :
    ‖P z - 1‖ ≤ 5 * Real.exp (-z.re) := by
  have h : ‖-logD z‖ ≤ 5/2 * Real.exp (-z.re) := (norm_neg _).le.trans (logD_bound hz)
  have h1 : ‖-logD z‖ ≤ 1 := by linarith [decay_ratio hz]
  rw [P_eq_exp (by linarith : 0<z.re)]
  have heq := norm_add_le (Complex.exp (-logD z) - 1 - (-logD z)) (-logD z)
  rw [sub_add_cancel] at heq
  refine heq.trans ?_
  have he := Complex.norm_exp_sub_one_sub_id_le h1
  nlinarith [norm_nonneg (-logD z)]

theorem P_at_infinity :
    ∃ C : ℝ, 0 < C ∧ ∀ z : ℂ, 1 ≤ z.re → ‖P z - 1‖ ≤ C * Real.exp (-z.re) :=
  ⟨5,by norm_num,fun _ hz => P_infty hz⟩

end
end A002956.Circle
