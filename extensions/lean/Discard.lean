import Recovery

/-! Removing a subcritical prefix costs less than any fixed geometric fraction
of the minimax radius. The statement is uniform in the original tail. -/
namespace A002956.Joint
noncomputable section
open Real Filter Minimax PolarEnvelope
open scoped Topology

theorem E_antitone (s : ℕ) : Antitone (E s) := by
  intro N M hNM
  obtain ⟨B,hB⟩ := Z_bounded s
  have h (K : ℕ) := _root_.Joint.minimax (W:=observe (Design.design s))
    (X:=K) (z:=Z s) (B:=B) (fun n _ => hB n)
  obtain ⟨f,hf⟩ := (h N).1
  exact (h M).2 ⟨f,fun n hn => hf n (hNM.trans hn)⟩

theorem scale_cube :
    Tendsto (fun s : ℕ => Tilt.scale s * X (s^3)) atTop (𝓝 0) := by
  have ht : Tendsto (fun s : ℕ => log (s:ℝ) / √(s:ℝ)) atTop (𝓝 0) := by
    simp only [Real.sqrt_eq_rpow]
    exact (isLittleO_log_rpow_atTop (by norm_num : (0:ℝ) < 1/2)).tendsto_div_nhds_zero.comp
      tendsto_natCast_atTop_atTop
  have hl := ht.sqrt
  rw [sqrt_zero] at hl
  refine hl.congr' (Eventually.of_forall fun s => ?_)
  change √(log (s:ℝ) / √(s:ℝ)) = Tilt.scale s * X (s^3)
  rw [Tilt.scale, X, Nat.cast_pow, pow_succ, Real.sqrt_mul (sq_nonneg _),
    Real.sqrt_sq (by positivity), Real.sqrt_mul (by positivity),
    Real.sqrt_div (log_natCast_nonneg _)]
  rw [show √(log (s:ℝ)) / s * (√(s:ℝ) * √(√(s:ℝ))) =
       √(log (s:ℝ)) * (√(s:ℝ) / s * √(√(s:ℝ))) by ring,
    Real.sqrt_div_self, ← div_eq_inv_mul, Real.sqrt_div_self, ← div_eq_mul_inv]

private theorem cube_below :
    ∃ u : ℝ, 0 < u ∧ u < exp 1 * L ∧
      ∀ᶠ s : ℕ in atTop, Tilt.scale s * X (s^3) ≤ u := by
  obtain ⟨u,hu,hu'⟩ := exists_between (mul_pos (exp_pos 1) L_pos)
  exact ⟨u,hu,hu',(scale_cube.eventually_lt_const hu).mono fun _ h => h.le⟩

theorem small_below {D : ℕ → ℕ} {u C ρ : ℝ}
    (hu : 0 < u) (hu' : u < exp 1 * L)
    (hD : ∀ᶠ s in atTop, Tilt.scale s * X (D s) ≤ u)
    (hC : 0 ≤ C) (hρ : 0 < ρ) :
    ∀ᶠ s : ℕ in atTop, ∀ N : ℕ, N ≤ D s → (C * √(s:ℝ))^s ≤ ρ^s * E s N := by
  have hh := half (N:=D) hu hu' hD
  have hg := gevrey_small (div_nonneg hC hρ.le)
  filter_upwards [H_pos,hg.eventually_lt hh (by norm_num : (0:ℝ) < 1/2)]
    with s hs h N hN
  have hlt := (div_lt_div_iff_of_pos_right hs).mp h
  rw [div_mul_eq_mul_div, div_pow] at hlt
  rw [mul_comm (ρ^s)]
  exact ((div_le_iff₀ (by positivity : 0 < ρ^s)).mp
    (hlt.le.trans (E_antitone s hN)))

theorem early_small {C ρ : ℝ} (hC : 0 ≤ C) (hρ : 0 < ρ) :
    ∀ᶠ s : ℕ in atTop, ∀ N : ℕ, N ≤ s^3 → (C * √(s:ℝ))^s ≤ ρ^s * E s N := by
  obtain ⟨u,hu,hu',hd⟩ := cube_below
  exact small_below (D:=fun s => s^3) hu hu' hd hC hρ

/-- Size of an arbitrary Gevrey-half perturbation relative to the optimum
on every tail that starts before the cubic cutoff. -/
theorem early_root {C : ℝ} (hC : 0 ≤ C) :
    ∃ D : ℝ, 0 < D ∧ ∀ᶠ s : ℕ in atTop, ∀ N : ℕ, N ≤ s^3 →
      (C * √(s:ℝ))^s ≤ (D * √(log (s:ℝ)) / √(s:ℝ))^s * E s N := by
  obtain ⟨u,hu,hu',hd⟩ := cube_below
  have hh := half (N:=fun s => s^3) hu hu' hd
  have ht : Tendsto (fun s : ℕ => Tilt.scale s * E s (s^3) ^ ((s:ℝ)⁻¹)) atTop (𝓝 L) :=
    root_transfer (s:=id) (E:=fun s => E s (s^3)) tendsto_id hh
  have hL := L_pos
  let D := (C+1)/(L/2)
  have hD : 0 < D := by unfold D; positivity
  refine ⟨D,hD,?_⟩
  filter_upwards [ht.eventually_const_lt (half_lt_self hL),eventually_gt_atTop 0]
    with s hs hs0 N hN
  let r := E s (s^3) ^ ((s:ℝ)⁻¹)
  have h : C * √(s:ℝ) ≤ D * √(log (s:ℝ)) / √(s:ℝ) * r := by
    calc
      _ ≤ (C+1)*√(s:ℝ) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = D * (L/2) * √(s:ℝ) := by rw [show D * (L/2) = C+1 from
        div_mul_cancel₀ _ (by positivity : L/2 ≠ 0)]
      _ ≤ D * (Tilt.scale s * r) * √(s:ℝ) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hs.le hD.le) (by positivity)
      _ = D * √(log (s:ℝ)) * (√(s:ℝ) / s) * r := by unfold Tilt.scale; ring
      _ = _ := by rw [Real.sqrt_div_self,div_eq_mul_inv]
  have hg := pow_le_pow_left₀ (by positivity) h s
  rw [mul_pow _ r,show r^s = E s (s^3) from Real.rpow_inv_natCast_pow
    (E_nonneg _ _) hs0.ne'] at hg
  exact hg.trans (mul_le_mul_of_nonneg_left (E_antitone s hN) (by positivity))

theorem discard_below {D : ℕ → ℕ} {u ρ : ℝ}
    (hu : 0 < u) (hu' : u < exp 1 * L)
    (hD : ∀ᶠ s in atTop, Tilt.scale s * X (D s) ≤ u)
    (hρ : 0 < ρ) :
    ∀ᶠ s : ℕ in atTop, ∀ N : ℕ, |E s N - E s (max N (D s))| ≤ ρ^s * E s N := by
  obtain ⟨S,C,hC,h,_,he⟩ := representation
  have small := small_below hu hu' hD (by positivity : 0 ≤ 2*C) hρ
  filter_upwards [small,h.unchanged (N:=D) hu hu' hD,h.bounded,he,eventually_gt_atTop 0]
    with s hs huD hb hE h0 N
  rcases le_total (D s) N with hn|hn
  · rw [max_eq_left hn,sub_self,abs_zero]
    exact mul_nonneg (by positivity) (E_nonneg _ _)
  rw [max_eq_right hn,abs_of_nonneg (sub_nonneg.mpr (E_antitone s hn))]
  have hp : P S s N ≤ P S s (D s) := by
    unfold P
    rw [huD]
    exact h.tail_le (m:=s) N (B:=Tilt.moment X S s) (fun n _ => le_csSup hb ⟨n,rfl⟩)
  have hg : 2*(C*√(s:ℝ))^s ≤ (2*C*√(s:ℝ))^s := by
    rw [mul_assoc, mul_pow (2:ℝ)]
    exact mul_le_mul_of_nonneg_right (le_self_pow₀ (by norm_num : (1:ℝ) ≤ 2) h0.ne') (by positivity)
  exact le_trans (by linarith only [hp,(abs_le.mp (hE N).2).2,
    (abs_le.mp (hE (D s)).2).1] : E s N - E s (D s) ≤ 2*(C*√(s:ℝ))^s)
    (hg.trans (hs N hn))

/-- Even the unrooted radius is stable under removal of the cubic prefix,
uniformly in the tail, at every geometric accuracy. -/
theorem discard_prefix {ρ : ℝ} (hρ : 0 < ρ) :
    ∀ᶠ s : ℕ in atTop, ∀ N : ℕ, |E s N - E s (max N (s^3))| ≤ ρ^s * E s N := by
  obtain ⟨u,hu,hu',hd⟩ := cube_below
  exact discard_below (D:=fun s => s^3) hu hu' hd hρ

end
end A002956.Joint
