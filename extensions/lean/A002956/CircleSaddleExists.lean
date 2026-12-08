import A002956.CircleSaddle

namespace A002956.Circle
open Elementary Filter Real
noncomputable section

theorem saddle_exists {g : ℕ} (hg : 0<g) :
    ∀ᶠ m : ℕ in atTop, ∃ t, Saddle g m t (X g m) := by
  filter_upwards [eventually_ge_atTop g,
    (X_limit hg).eventually (eventually_ge_atTop (2 * c g))] with m hm hx
  have hp : (0:ℝ)<g := by exact_mod_cast hg
  have hT : 0 < T g m := by unfold T; linarith [show (g:ℝ)≤m by exact_mod_cast hm]
  have xp : 0 < X g m := by unfold X; positivity
  let u := Real.sqrt ((g:ℝ)/T g m)
  let t := 2*π*u
  have hu : 0<u := by unfold u; positivity
  have tp : 0<t := by unfold t; positivity
  have hs : u^2 = (g:ℝ)/T g m := Real.sq_sqrt (by positivity)
  have he : X g m = π * (u*T g m)/6 := by
    unfold X
    rw [← Real.sqrt_sq (show 0≤u*T g m by positivity),mul_pow,hs]
    rw [show (g:ℝ)/T g m * T g m^2 = g*T g m by field_simp; ring]
  have tx : t * X g m = c g := by
    rw [he]
    unfold t c
    calc
      _ = π^2/3 * (u^2 * T g m) := by ring
      _ = _ := by rw [hs,div_mul_cancel₀ _ hT.ne']; ring
  refine ⟨t,hg,xp,tp,?_,rfl,tx,?_,?_⟩
  · apply le_of_mul_le_mul_right _ xp
    linarith
  · rw [he]
    unfold t T
    ring
  · have hu' : t/(2*π)=u := by unfold t; field_simp
    have hr : ((g:ℝ)/T g m)^A g=u*u^((g:ℝ)/2) := by
      rw [← hs,← Real.rpow_natCast_mul hu.le]
      rw [show (↑(2:ℕ):ℝ)*A g=1+(g:ℝ)/2 by unfold A; push_cast; ring,
        Real.rpow_add hu,Real.rpow_one]
    rw [Polar.scale,amp,hu',hr]
    unfold t
    ring

end
end A002956.Circle
