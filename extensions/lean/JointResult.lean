import Transition

/-! # Relative equivalents on the two open sides of the transitions -/
namespace A002956.Joint
noncomputable section
open Filter Real Minimax PolarEnvelope
open scoped Topology

theorem half_uniform {u : ℝ} (hu : 0 < u) (hu' : u < exp 1 * L)
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ s : ℕ in atTop, ∀ N : ℕ, Tilt.scale s * X N ≤ u →
      |E s N / H s - 1/2| < ε := by
  classical
  let bad := fun s N => Tilt.scale s * X N ≤ u ∧ ¬ |E s N / H s - 1/2| < ε
  have hx (s : ℕ) : ∃ N, Tilt.scale s * X N ≤ u ∧ ((∃ n, bad s n) → bad s N) := by
    by_cases h : ∃ n, bad s n
    · exact ⟨_,h.choose_spec.1,fun _ => h.choose_spec⟩
    · exact ⟨0,by simpa [X] using hu.le,fun hp => (h hp).elim⟩
  choose N hn using hx
  have ha := Metric.tendsto_nhds.mp (half (N:=N) hu hu'
    (Eventually.of_forall fun m => (hn m).1)) ε hε
  filter_upwards [ha] with s hs
  intro n h
  by_contra hbad
  exact ((hn s).2 ⟨n,h,hbad⟩).2 (by simpa [Real.dist_eq] using hs)

theorem budget_endpoint (N : ℕ) :
    Tendsto (fun b => E (degree b) N / H (degree b)) atTop (𝓝 (1/2)) :=
  (endpoint N).comp degree_top

/-- A quantitative separation of scales up to any fixed margin before the floor. -/
theorem gevrey_before {C d η : ℝ} (hc : 0 < C) (hd : d + η < 1/2) :
    ∀ᶠ b : ℕ in atTop, ∀ N : ℕ, 0 < N → loss (degree b) N ≤ d →
      (C * √(degree b:ℝ))^(degree b) ≤ exp (-η * Tilt.z (degree b)) * E (degree b) N := by
  obtain ⟨ε,hε,he⟩ := exists_between (show 0 < (1/2 - d - η)/2 by linarith)
  have hg := (_root_.Joint.gevrey_log_root hc).eventually_lt_const
    (exp_lt_exp.mpr (show (1:ℝ)/2 < 1/2 + ε by linarith))
  filter_upwards [degree_top.eventually hg,second_uniform ε hε,
    degree_top.eventually (eventually_gt_atTop 1)] with b hb hr hs N hn hv
  have hp : 0 < (C * √(degree b:ℝ))^(degree b) := by positivity
  have hE : 0 < E (degree b) N :=
    lt_of_lt_of_le (by positivity) (budget_lower b hn)
  have hz := Tilt.z_pos hs
  change ((C * √(degree b:ℝ))^(degree b)) ^ (Tilt.z (degree b))⁻¹ < _ at hb
  rw [Real.rpow_def_of_pos hp,exp_lt_exp,← div_eq_mul_inv] at hb
  have h₁ : 1-d-ε ≤ log (E (degree b) N) / Tilt.z (degree b) := by
    have hv' : 1-d ≤ exponent (degree b) N := (sub_le_sub_left hv 1).trans (le_max_right _ _)
    linarith only [(abs_lt.mp (hr N hn)).1,hv']
  rw [← log_le_log_iff hp (mul_pos (exp_pos _) hE),log_mul (exp_pos _).ne' hE.ne',log_exp]
  linarith only [(div_lt_iff₀ hz).mp hb,(le_div_iff₀ hz).mp h₁,
    mul_lt_mul_of_pos_right he hz]

/-- The scalar early equivalent has the same quantitative separation. -/
theorem raw_before {d η : ℝ} (hd : d + η < 1/2) :
    ∀ᶠ b : ℕ in atTop, ∀ N : ℕ, 0 < N → loss (degree b) N ≤ d →
      |2 * E (degree b) N - raw (degree b) N| ≤ exp (-η * Tilt.z (degree b)) * E (degree b) N := by
  obtain ⟨C,hC,h⟩ := raw_estimate
  filter_upwards [gevrey_before hC hd] with b hb N hn hv
  exact (h _ (degree_pos b) N).trans (hb N hn hv)

/-- Until the information floor catches the analytic term, half the tail
supremum of the original error is the sharp multiplicative answer. -/
theorem relative_uniform {d : ℝ} (hd : d < 1/2) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ b : ℕ in atTop, ∀ N : ℕ, 0 < N → loss (degree b) N ≤ d →
      |E (degree b) N / raw (degree b) N - 1/2| < ε := by
  obtain ⟨η,hη,hη'⟩ := exists_between (sub_pos.mpr hd)
  have ht : Tendsto (fun b => exp (-η * Tilt.z (degree b))) atTop (𝓝 0) :=
    tendsto_exp_atBot.comp ((Tilt.z_top.comp degree_top).const_mul_atTop_of_neg (neg_lt_zero.mpr hη))
  filter_upwards [raw_before (d:=d) (η:=η) (by linarith),
    ht.eventually_lt_const (lt_min (by positivity : 0 < 2*ε) zero_lt_one)] with b hb he N hn hv
  have hp : 0 < E (degree b) N := lt_of_lt_of_le
    (by have := degree_pos b; positivity) (budget_lower b hn)
  have h := (hb N hn hv).trans_lt (mul_lt_mul_of_pos_right he hp)
  have h₁ : E (degree b) N ≤ raw (degree b) N := by
    linarith only [(abs_lt.mp h).2,mul_le_mul_of_nonneg_right (min_le_right (2*ε) 1) hp.le]
  have hr := hp.trans_le h₁
  have h₂ := abs_lt.mp (h.trans_le (mul_le_mul (min_le_left _ _) h₁ hp.le (by positivity)))
  rw [abs_lt,lt_sub_iff_add_lt,lt_div_iff₀ hr,sub_lt_iff_lt_add,div_lt_iff₀ hr]
  constructor <;> linarith only [h₂]

end
end A002956.Joint
