import PolarBessel

namespace A002956.ArcBessel
open Real Circle PositiveStencil Finset Elementary
noncomputable section
variable {g m : ℕ} {t x : ℝ}

lemma all_arc_error (h : Saddle g m t x) :
    |amp g t * t * polarArcs g (polarDepth g) x - π * replacement g m| ≤
      80 * amp g t * 6^g * exp (polarDepth g+x-x/(35*π^2)) := by
  have ht := h.tp
  have ha : 0 ≤ amp g t := by unfold amp; positivity
  have he : (polarDepth g:ℝ) ≤ polarDepth g + x - x/(35*π^2) := by
    have hx : x/(35*π^2) ≤ x := div_le_self h.xp.le (by nlinarith [Real.two_le_pi])
    linarith
  unfold replacement polarArcs
  rw [mul_sum,mul_sum,← sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ j ∈ range (polarDepth g), amp g t * t * (partitions g j:ℝ) * (40*2^g) :=
      sum_le_sum fun j hj => one_arc_error h ((polarDepth_iff _ _).mp (mem_range.mp hj)) _
    _ = (amp g t * t) * (∑ j ∈ range (polarDepth g), (partitions g j:ℝ)) * (40*2^g) := by
      rw [mul_sum,sum_mul]
    _ ≤ amp g t * (2*3^g*exp (polarDepth g+x-x/(35*π^2))) * (40*2^g) := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact mul_le_mul (mul_le_of_le_one_right ha (by linarith [h.small]))
        ((polar_mass g _).trans (mul_le_mul_of_nonneg_left (exp_monotone he) (by positivity)))
        (sum_nonneg fun _ _ => by positivity) ha
    _ = _ := by rw [show (6:ℝ) = 3*2 by norm_num,mul_pow]; ring

/-- Unconditional replacement of a colored partition number by the sum
of *all* the positive saddles, written as actual positive Bessel series. -/
theorem partition_bessel (hg : 0 < g) (hm : g ≤ m) (hx : 2*Circle.c g ≤ X g m) :
    |(partitions g m:ℝ) - replacement g m| ≤
      100 * 6^g * exp (polarDepth g + X g m - X g m/(35*π^2)) := by
  obtain ⟨t,h⟩ := finite_saddle hg hm hx
  have ht := h.tp
  have ha : 0 ≤ amp g t := by unfold amp; positivity
  have hu : amp g t ≤ 1 := by
    apply Real.rpow_le_one (by positivity) _ (by positivity)
    exact (div_le_one (by positivity)).mpr (by linarith [h.small,Real.two_le_pi])
  have he := all_polar_arcs hg hm hx
  dsimp only at he
  rw [show Circle.c g / X g m = t by rw [← h.tx,mul_div_cancel_right₀ _ h.xp.ne']] at he
  have hb := (abs_sub_le (π * partitionPart g m) _ (π * replacement g m)).trans
    (add_le_add he (all_arc_error h))
  rw [← mul_sub,abs_mul,abs_of_pos Real.pi_pos] at hb
  apply (le_mul_of_one_le_left (abs_nonneg _) (show 1 ≤ π by linarith [Real.two_le_pi])).trans
  apply hb.trans
  rw [← add_mul,← add_mul,← add_mul]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    ((mul_le_of_le_one_right (by positivity) hu).trans (by linarith [Real.pi_lt_four]))
    (by positivity)) (by positivity)

theorem replacement_eq (g m : ℕ) :
    replacement g m = ∑ j ∈ range (g+1),
      if 24*j < g then bessel g j (partitions g j) ((m:ℝ)-g/24) else 0 := by
  rw [replacement,← sum_filter]
  refine sum_congr ?_ fun _ _ => rfl
  ext j
  simp only [mem_filter,mem_range,polarDepth_iff]
  omega

end
end A002956.ArcBessel
