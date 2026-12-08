import PolarEnvelope

/-!
# The exact uniform type from two independent remainder estimates

The analytic hypotheses are (a) a global power term plus a decaying
secondary term, (b) a matching positive secondary term on one family
of inputs indexed by the truncation order. Neither assumes that a
supremum is attained. All powers and suprema are on the nonnegative
scaled absolute errors. Order zero plays no role.
-/
open Real Filter
open scoped Topology
noncomputable section
namespace A002956.PolarEnvelope

def scale (m : ℕ) := √(log (m:ℝ)) / (m:ℝ)
def pole (m : ℕ) (X V b : ℝ) := X * exp (-(b*(V/m)))
def maxError (f : ℕ → ℕ → ℝ) (m : ℕ) := sSup (Set.range (f m))

theorem pole_pow {m : ℕ} (hm : 0 < m) (X V b : ℝ) :
    (pole m X V b)^m = X^m * exp (-(b*V)) := by
  unfold pole
  rw [mul_pow, ← exp_nat_mul]
  congr 2
  have h : (m:ℝ) ≠ 0 := by positivity
  field_simp; ring

theorem scale_nonneg (m : ℕ) : 0 ≤ scale m := by unfold scale; positivity
theorem scale_pos {m : ℕ} (hm : 1 < m) : 0 < scale m := by
  have h : (1:ℝ) < m := by exact_mod_cast hm
  exact div_pos (sqrt_pos_of_pos (log_pos h)) (by linarith)

theorem scale_small (C : ℝ) :
    Tendsto (fun m : ℕ => scale m * (C * √(m:ℝ))) atTop (𝓝 0) := by
  have he : Tendsto (fun m : ℕ => log (m:ℝ) / (m:ℝ)) atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp tendsto_natCast_atTop_atTop
  have h := he.sqrt.const_mul C
  rw [sqrt_zero, mul_zero] at h
  refine h.congr' (Eventually.of_forall fun m => ?_)
  change C * √(log (m:ℝ) / (m:ℝ)) = scale m * (C * √(m:ℝ))
  rw [scale, sqrt_div (log_natCast_nonneg _),
    show √(log (m:ℝ)) / m * (C * √(m:ℝ)) =
      C * (√(log (m:ℝ)) * (√(m:ℝ)/m)) by ring, sqrt_div_self, ← div_eq_mul_inv]

theorem scale_limit : Tendsto scale atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (scale_small 1) (Eventually.of_forall scale_nonneg) ?_
  filter_upwards [eventually_gt_atTop 0] with m hm
  exact le_mul_of_one_le_right (scale_nonneg m) (by
    rw [one_mul]; exact Real.one_le_sqrt.mpr (by exact_mod_cast hm))

theorem scaled_square {X V b : ℝ} {m : ℕ} (_hm : 0 < m) (hV : 1 < V)
    (h : 2 * log V * X^2 = V^2) :
    (scale m * pole m X V b)^2 = envelope b m V := by
  rw [scale,pole,mul_pow,div_pow,sq_sqrt (log_natCast_nonneg _),mul_pow]
  have hl := log_pos hV
  rw [show X^2 = V^2 / (2*log V) by
    rw [eq_div_iff (by positivity : 2*log V ≠ 0),mul_comm]; exact h]
  unfold envelope
  ring

private theorem finite_pole (X V b : ℝ) :
    Tendsto (fun m : ℕ => scale m * pole m X V b) atTop (𝓝 0) := by
  have he := (tendsto_const_nhds (x:=V)).div_atTop
    (tendsto_natCast_atTop_atTop (R:=ℝ))
  have he' : Tendsto (fun m : ℕ => exp (-(b*(V/m)))) atTop (𝓝 (exp (-(b*0)))) :=
    Real.continuous_exp.continuousAt.tendsto.comp (he.const_mul b).neg
  have h := scale_limit.mul (he'.const_mul X)
  rw [zero_mul] at h
  exact h

variable {X V B : ℕ → ℝ} {A : ℝ}

theorem uniform_pole (ha : 0 < A) (hv : Tendsto V atTop atTop)
    (hs : ∀ᶠ n in atTop, 2 * log (V n) * X n ^ 2 = V n ^ 2)
    (hb : Tendsto B atTop (𝓝 A)) {u : ℝ} (hu : √(typeSq A) < u) :
    ∀ᶠ m in atTop, ∀ n, scale m * pole m (X n) (V n) (B n) < u := by
  have hu' := lt_of_le_of_lt (sqrt_nonneg _) hu
  have hs0 : 0 ≤ typeSq A := by unfold typeSq; positivity
  have hsq : typeSq A < u^2 := (sqrt_lt hs0 hu'.le).mp hu
  have hl : Tendsto (fun n => typeSq (B n) + exp (-1) / (4*B n*log (V n)))
      atTop (𝓝 (typeSq A)) := by
    have h1 := ((((tendsto_const_nhds (x:=exp (-1))).div hb ha.ne').pow 2).div_const 2)
    have h2 := ((tendsto_const_nhds (x:=exp (-1))).div (hb.const_mul 4)
      (by positivity : (4:ℝ)*A ≠ 0)).div_atTop (tendsto_log_atTop.comp hv)
    have h := h1.add h2
    rw [add_zero] at h
    refine h.congr' (Eventually.of_forall fun n => ?_)
    change _ + exp (-1) / (4 * B n) / log (V n) = _
    rw [div_div]; rfl
  obtain ⟨N,hN⟩ := eventually_atTop.mp
    (((hv.eventually (eventually_gt_atTop 1)).and hs).and
      ((hb.eventually_const_lt ha).and (hl.eventually_lt_const hsq)))
  have hf : ∀ᶠ m in atTop, ∀ n ∈ Finset.range N, scale m * pole m (X n) (V n) (B n) < u :=
    (eventually_all_finset _).mpr fun n _ => (finite_pole _ _ _).eventually_lt_const hu'
  filter_upwards [hf,eventually_gt_atTop 0] with m hm hm0 n
  rcases lt_or_ge n N with hn | hn
  · exact hm _ (Finset.mem_range.mpr hn)
  obtain ⟨⟨hv',hs'⟩,hb',h'⟩ := hN n hn
  apply lt_of_pow_lt_pow_left₀ 2 hu'.le
  rw [scaled_square hm0 hv' hs']
  exact (envelope_le hb' (by positivity : (0:ℝ) < m) hv').trans_lt h'

theorem attained_pole (ha : 0 < A) (hv : Tendsto V atTop atTop)
    (hx : ∀ᶠ n in atTop, 0 ≤ X n)
    (hs : ∀ᶠ n in atTop, 2 * log (V n) * X n ^ 2 = V n ^ 2)
    (hb : Tendsto B atTop (𝓝 A)) (hr : Tendsto (fun m => V m / (m:ℝ)) atTop (𝓝 (1/A))) :
    Tendsto (fun m => scale m * pole m (X m) (V m) (B m)) atTop (𝓝 (√(typeSq A))) := by
  refine (attained ha hb tendsto_natCast_atTop_atTop hv hr).sqrt.congr' ?_
  filter_upwards [eventually_gt_atTop 0, hv.eventually (eventually_gt_atTop 1),hx,hs]
    with m hm hv' hx' hs'
  rw [← scaled_square hm hv' hs']
  exact sqrt_sq (mul_nonneg (scale_nonneg _) (mul_nonneg hx' (exp_pos _).le))

end A002956.PolarEnvelope
