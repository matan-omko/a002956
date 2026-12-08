import A002956.CircleEstimate

namespace A002956.AllColors
open Elementary Filter Topology Asymptotics
noncomputable section

/-- For any fixed positive number of colors, the difference between the
normalized coefficient and its central arc is smaller than every power. -/
theorem saddle_flat {g : ℕ} (hg : 0 < g) (k : ℕ) :
    ∀ᶠ m : ℕ in atTop,
      |partitionPart g m / Polar.scale g m - CircleArc.normalized g (X g m)| ≤
        1 / (X g m)^k := by
  obtain ⟨C,δ,hC,hδ,est⟩ := Circle.saddle_estimate g hg
  filter_upwards [Circle.saddle_exists hg,
    (X_limit hg).eventually (eventually_ge_atTop (1:ℝ)),
    (X_limit hg).eventually (Circle.decay_power hδ k (2*C/Circle.c g))] with m h hx hp
  obtain ⟨t,s⟩ := h
  exact (Circle.saddle_error s hx hC (est s)).trans hp

/-- The same algebraic remainder order transfers to the exact coefficient. -/
theorem transfer {g : ℕ} (hg : 0 < g) (k : ℕ) (f : ℝ → ℝ)
    (rem : ∃ D : ℝ, 0 ≤ D ∧ ∀ x : ℝ, 0 < x →
      |CircleArc.normalized g x - f x| ≤ D / x^k) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ m : ℕ in atTop,
      |partitionPart g m / Polar.scale g m - f (X g m)| ≤ C / (X g m)^k := by
  obtain ⟨D,hD,he⟩ := rem
  refine ⟨1+D,by positivity,?_⟩
  filter_upwards [saddle_flat hg k,
    (X_limit hg).eventually (eventually_gt_atTop (0:ℝ))] with m h hx
  exact (abs_sub_le _ (CircleArc.normalized g (X g m)) _).trans
    ((add_le_add h (he _ hx)).trans_eq (add_div _ _ _).symm)

theorem scale_pos {g m : ℕ} (hg : 0 < g) (hm : g ≤ m) : 0 < Polar.scale g m := by
  have hT : 0 < T g m := by
    have gp : (0:ℝ)<g := by exact_mod_cast hg
    unfold T
    linarith [show (g:ℝ)≤m by exact_mod_cast hm]
  unfold Polar.scale X
  positivity

theorem half_power_le {g m : ℕ} (hg : 0 < g) (hm : g ≤ m) (d : ℕ) :
    (m:ℝ)^(((d:ℝ)+1)/2) ≤ X g m^(d+1) := by
  rw [show ((d:ℝ)+1)/2 = 1/2*↑(d+1:ℕ) by push_cast; ring,
    Real.rpow_mul_natCast (Nat.cast_nonneg m),← Real.sqrt_eq_rpow]
  exact pow_le_pow_left₀ (Real.sqrt_nonneg _) (Polar.lower_x hg hm) _

theorem relative_transfer {g d : ℕ} (hg : 0 < g) (f : ℝ → ℝ)
    (hf : Tendsto f atTop (𝓝 1))
    (rem : ∃ C : ℝ, 0 < C ∧ ∀ᶠ m : ℕ in atTop,
      |partitionPart g m / Polar.scale g m - f (X g m)| ≤ C / (X g m)^(d+1)) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ m : ℕ in atTop,
      |partitionPart g m - Polar.scale g m * f (X g m)| ≤
        C * partitionPart g m / (m:ℝ)^(((d:ℝ)+1)/2) := by
  obtain ⟨C,hC,he⟩ := rem
  have hp : Tendsto (fun x : ℝ => x^(d+1)) atTop atTop :=
    tendsto_pow_atTop (Nat.succ_ne_zero _)
  refine ⟨2*C,by positivity,?_⟩
  filter_upwards [he,eventually_ge_atTop g,
    (X_limit hg).eventually (hp.eventually (eventually_gt_atTop (4*C))),
    (X_limit hg).eventually (hf.eventually (lt_mem_nhds (by norm_num : (3:ℝ)/4<1)))]
    with m h hm hp' hs
  have mp : 0<m := hg.trans_le hm
  have hsc := scale_pos hg hm
  have hxp : 0<X g m^(d+1) := by linarith
  have hb : C/X g m^(d+1) ≤ 1/4 := by rw [div_le_iff₀ hxp]; linarith
  have ha : 1/2 ≤ partitionPart g m / Polar.scale g m := by
    linarith [(abs_le.mp (h.trans hb)).1]
  have hP := (le_div_iff₀ hsc).mp ha
  have hn : 0≤partitionPart g m := by linarith
  rw [show partitionPart g m - Polar.scale g m * f (X g m)
      = Polar.scale g m*(partitionPart g m/Polar.scale g m - f (X g m)) by
        rw [mul_sub,mul_div_cancel₀ _ hsc.ne'],abs_mul,abs_of_pos hsc]
  apply (mul_le_mul_of_nonneg_left h hsc.le).trans
  rw [← mul_div_assoc]
  apply le_trans _ (div_le_div_of_nonneg_left (by positivity) (by positivity)
    (half_power_le hg hm d))
  apply div_le_div_of_nonneg_right _ hxp.le
  nlinarith [mul_le_mul_of_nonneg_left hP hC.le]

end
end A002956.AllColors
