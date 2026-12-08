import CostRemainder

/-!
# Effective logarithmic error along the actual divisor set

The hypothesis separates the analytic estimate for a single row from
the arithmetic operation of minimizing the cost and summing the rows.
-/
open Filter Finset Real
open scoped Topology
noncomputable section
namespace A002956.ArithmeticLaw

theorem rootLoss_tendsto :
    Tendsto (fun n : ℕ => √(D n) * log (2*D n)^5 / D n) atTop (𝓝 0) := by
  have ht : Tendsto (fun n : ℕ => 2*D n) atTop atTop := by
    apply tendsto_atTop.mpr
    intro b
    filter_upwards [D_tendsto.eventually (eventually_ge_atTop (b/2))] with n hn
    linarith
  have hl := ((isLittleO_log_rpow_rpow_atTop ((5:ℕ):ℝ)
      (by norm_num : (0:ℝ) < 1/2)).tendsto_div_nhds_zero.comp ht).const_mul (√2)
  rw [mul_zero] at hl
  refine hl.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  have hp := D_pos hn
  have hs := sqrt_pos.mpr hp
  simp only [Function.comp_apply,rpow_natCast,← sqrt_eq_rpow, sqrt_mul (by norm_num : (0:ℝ) ≤ 2)]
  field_simp
  linear_combination -(√2 * log (2*D n)^5) * (sq_sqrt hp.le)

theorem logLoss_tendsto {α : Type*} {l : Filter α} {n : α → ℕ}
    (hn : Tendsto n l atTop)
    (hm : Tendsto (fun i => D (n i) / √(n i:ℝ)) l (𝓝 0)) :
    Tendsto (fun i => logLoss (n i) / D (n i)) l (𝓝 0) := by
  have h := (rootLoss_tendsto.comp hn).add hm
  rw [add_zero] at h
  refine h.congr' ?_
  filter_upwards [hn.eventually (eventually_gt_atTop 0)] with i hi
  have hp := D_pos hi
  simp only [Function.comp_apply, logLoss,defectError,one_mul,add_div]
  congr 1
  field_simp
  ring

theorem loss_absorbed {ξ K : ℝ} (hx : 0 < ξ) (hk : 0 ≤ K) :
    ∃ η : ℝ, 0 < η ∧ ∀ᶠ n : ℕ in atTop, D n ≤ η * √(n:ℝ) →
      D n + 512*K*logLoss n + log 2 ≤ ξ * √(n:ℝ) := by
  let η := min 1 (ξ / (2+1024*K))
  have hpos : 0 < η := lt_min one_pos (by positivity)
  have hcap : η*(2+1024*K) ≤ ξ := (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  refine ⟨η,hpos,?_⟩
  filter_upwards [eventually_gt_atTop 0, D_tendsto.eventually (eventually_ge_atTop (log 2)),
    rootLoss_tendsto.eventually (gt_mem_nhds one_pos)] with n hn hd hlog
  intro hl
  have hp := D_pos hn
  have hm : D n ≤ √(n:ℝ) :=
    hl.trans (mul_le_of_le_one_left (by positivity) (min_le_left _ _))
  have he : (D n)^2 / √(n:ℝ) ≤ D n := by
    rw [div_le_iff₀ (by positivity),sq]
    exact mul_le_mul_of_nonneg_left hm hp.le
  have hw : logLoss n ≤ 2*D n := by
    unfold logLoss defectError
    linarith only [he,(div_lt_iff₀ hp).mp hlog]
  have hb := mul_le_mul_of_nonneg_left hw (show 0 ≤ 512*K by positivity)
  have ha := mul_le_mul_of_nonneg_left hl (show 0 ≤ 2+1024*K by positivity)
  have hr := mul_le_mul_of_nonneg_right hcap (sqrt_nonneg (n:ℝ))
  linarith only [hb,ha,hr,hd]

/-- The central range needs a sharp estimate. A coarse half-cost bound
suffices for all other divisors, including those with zero contribution. -/
structure FineRows (a : ℕ → ℕ → ℝ) (K : ℝ) : Prop where
  nonneg : 0 ≤ K
  estimates : ∃ G δ : ℝ, 0 < G ∧ 0 < δ ∧ ∀ᶠ n : ℕ in atTop,
    ∀ g ∈ small n, 0 ≤ a n g ∧ a n g ≤ exp (-(cost n g)/2) ∧
      (G ≤ (g:ℝ) → (g:ℝ) ≤ δ * √(n:ℝ) →
        0 < a n g ∧ |log (a n g) + cost n g| ≤ K * rowLoss n g)

theorem FineRows.effective {a : ℕ → ℕ → ℝ} {r : ℕ → ℝ} {K ξ : ℝ}
    (h : FineRows a K) (hx : 0 < ξ)
    (hr : ∀ᶠ n in atTop, |r n - ∑ g ∈ small n, a n g| ≤ exp (-ξ * √(n:ℝ))) :
    ∃ η : ℝ, 0 < η ∧ ∀ᶠ n : ℕ in atTop, D n ≤ η * √(n:ℝ) →
      0 < r n ∧ |log (r n) + D n| ≤ (512*K+9)*logLoss n := by
  obtain ⟨G,δ,hG,hδ,rows⟩ := h.estimates
  obtain ⟨b,hb,hedge⟩ := edge_cost hG hδ
  obtain ⟨u,hu,hloss⟩ := loss_absorbed hx h.nonneg
  refine ⟨min u (b/8),lt_min hu (by positivity),?_⟩
  filter_upwards [rows,hr,hloss,eventually_gt_atTop 0,
    D_tendsto.eventually (eventually_ge_atTop 16)] with n hn hres hle np hd
  intro hsmall
  have hk := h.nonneg
  have hp : 0 < √(n:ℝ) := by positivity
  have h1 := hsmall.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) hp.le)
  have h2 := hsmall.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) hp.le)
  have near (g : ℕ) (hg : g ∈ small n) (hl : cost n g ≤ 4*D n) :
      0 < a n g ∧ |log (a n g) + cost n g| ≤ 512*K*logLoss n := by
    have hb' : cost n g < b * √(n:ℝ) := by linarith only [h2,hl,mul_pos hb hp]
    have hw : ¬((g:ℝ) < G ∨ δ * √(n:ℝ) < g) :=
      fun hp' => not_le_of_gt hb' (hedge n g hg hp')
    obtain ⟨hp',he⟩ := (hn g hg).2.2 (not_lt.mp fun ht => hw (.inl ht))
      (not_lt.mp fun ht => hw (.inr ht))
    have hw' := mul_le_mul_of_nonneg_left (rowLoss_bound np hd hg hl) hk
    exact ⟨hp',he.trans (by linarith only [hw'])⟩
  obtain ⟨j,hj,hmin⟩ := D_eq np
  have he : 0 ≤ 512*K*logLoss n := by
    have hr' : 0 ≤ logLoss n := defectError_nonneg zero_le_one hp.le (by linarith)
    positivity
  have low : exp (-D n-512*K*logLoss n) ≤ a n j := by
    obtain ⟨hp',he'⟩ := near j hj (by linarith)
    exact (le_log_iff_exp_le hp').mp (by linarith only [(abs_le.mp he').1,hmin])
  have up (g : ℕ) (hg : g ∈ small n) (hl : cost n g ≤ 4*D n) :
      a n g ≤ exp (-(cost n g)+512*K*logLoss n) := by
    obtain ⟨hp',he'⟩ := near g hg hl
    exact (log_le_iff_le_exp hp').mp (by linarith only [(abs_le.mp he').2])
  have main := finite_log hj (D_pos np).le he (fun _ hg => D_le hg)
    (fun g hg => (hn g hg).1) (fun g hg => (hn g hg).2.1) low up
    (half_exp_error (hle h1) hres)
  exact ⟨main.1,main.2.trans (by linarith only [cardLoss_bound np hd])⟩

end A002956.ArithmeticLaw
