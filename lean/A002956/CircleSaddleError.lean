import A002956.CircleSaddleExists

namespace A002956.Circle
open Elementary Filter Real Topology
noncomputable section

theorem decay_power {δ : ℝ} (hδ : 0<δ) (k : ℕ) (B : ℝ) :
    ∀ᶠ x : ℝ in atTop, B*x^2*Real.exp (-(δ*x)) ≤ 1/x^k := by
  have ht : Tendsto (fun x : ℝ => B/δ^(k+2) *
      ((δ*x)^(k+2)*Real.exp (-(δ*x)))) atTop (𝓝 0) := by
    have h := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero (k+2)).comp
      (tendsto_id.const_mul_atTop hδ)
    simpa only [mul_zero] using h.const_mul (B/δ^(k+2))
  filter_upwards [ht.eventually (gt_mem_nhds zero_lt_one),
    eventually_gt_atTop (0:ℝ)] with x hh hx
  rw [le_div_iff₀ (by positivity)]
  apply le_trans _ hh.le
  apply le_of_eq
  rw [mul_pow,← mul_assoc,← mul_assoc,div_mul_cancel₀ _ (by positivity : δ^(k+2)≠0),pow_add]
  ring

theorem saddle_error {g m : ℕ} {t x C δ : ℝ} (s : Saddle g m t x) (hx : 1≤x)
    (hC : 0≤C) (est : |π * partitionPart g m - amp g t * t * arc g x| ≤
      C * amp g t * Real.exp x * Real.exp (-(δ*x))) :
    |partitionPart g m / Polar.scale g m - CircleArc.normalized g x| ≤
      (2*C/c g)*x^2*Real.exp (-(δ*x)) := by
  have hp := s.tp
  have xp := s.xp
  have ha : 0<amp g t := by unfold amp; positivity
  have hsc : 0<Polar.scale g m := by rw [s.scale_eq]; positivity
  have hs : Real.sqrt (2*π*x) ≤ 2*π*x := by
    have h : 1≤2*π*x := by nlinarith [Real.two_le_pi]
    exact Real.sqrt_le_iff.mpr ⟨by positivity, le_self_pow₀ h (by decide)⟩
  have he : partitionPart g m / Polar.scale g m - CircleArc.normalized g x =
      (π * partitionPart g m - amp g t * t * arc g x) / (π * Polar.scale g m) := by
    change partitionPart g m / Polar.scale g m -
      Real.sqrt (2*π*x)*Real.exp (-x)/π*arc g x = _
    rw [s.scale_eq,Real.exp_neg]
    field_simp
    ring
  rw [he,abs_div,abs_of_pos (show 0<π*Polar.scale g m by positivity)]
  apply (div_le_div_of_nonneg_right est (by positivity : 0≤π*Polar.scale g m)).trans
  calc
    _ = C * Real.sqrt (2*π*x) * Real.exp (-(δ*x)) / (π*t) := by
      rw [s.scale_eq]
      field_simp; ring
    _ ≤ C * (2*π*x) * Real.exp (-(δ*x)) / (π*t) := by gcongr
    _ = _ := by rw [← s.tx]; field_simp; ring

end
end A002956.Circle
