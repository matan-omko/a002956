import A002956.BandsConstant

namespace A002956.SecondOrder
open Filter Topology
noncomputable section

/-- The arithmetic coefficient left after multiplying the relative
correction by the fourth root of the group order. -/
def oscillation (n : ℕ) : ℝ :=
  if 2∣n then (32/3:ℝ)^(1/4:ℝ) * ((n/2).totient:ℝ)/n.totient else 0

theorem oscillation_nonneg (n : ℕ) : 0 ≤ oscillation n := by
  unfold oscillation
  split <;> positivity

theorem oscillation_zero {k : ℕ} (hk : 0<k) :
    oscillation (4*k) = (32/3:ℝ)^(1/4:ℝ)/2 := by
  have hp : (0:ℝ)<(2*k).totient := by
    exact_mod_cast Nat.totient_pos.mpr (show 0<2*k by omega)
  rw [oscillation,if_pos (by omega),show 4*k/2=2*k by omega,show 4*k=2*(2*k) by omega,
    Nat.totient_mul_of_prime_of_dvd (n:=2*k) Nat.prime_two (by omega),Nat.cast_mul,Nat.cast_ofNat]
  field_simp; ring

theorem oscillation_two (k : ℕ) :
    oscillation (4*k+2) = (32/3:ℝ)^(1/4:ℝ) := by
  have hp : (0:ℝ)<(2*k+1).totient := by
    exact_mod_cast Nat.totient_pos.mpr (show 0<2*k+1 by omega)
  rw [oscillation,if_pos (by omega),show (4*k+2)/2=2*k+1 by omega,
    show 4*k+2=2*(2*k+1) by omega,
    Nat.totient_mul_of_prime_of_not_dvd Nat.prime_two (by omega),
    show (2:ℕ)-1=1 by decide,one_mul,mul_div_cancel_right₀ _ hp.ne']

theorem oscillation_odd (k : ℕ) : oscillation (2*k+1) = 0 := by
  rw [oscillation,if_neg (by omega)]

theorem oscillation_le (n : ℕ) : oscillation n ≤ (32/3:ℝ)^(1/4:ℝ) := by
  have hp : 0≤(32/3:ℝ)^(1/4:ℝ) := by positivity
  by_cases hn : n=0
  · subst n
    simpa [oscillation] using hp
  by_cases h : 4∣n
  · obtain ⟨k,rfl⟩ := h
    rw [oscillation_zero (by omega : 0<k)]
    linarith
  by_cases hh : 2∣n
  · rw [show n=4*(n/4)+2 by omega,oscillation_two]
  · rw [oscillation,if_neg hh]
    exact hp

private theorem subsequence {f : ℕ → ℝ} {u : ℕ → ℕ} {c : ℝ}
    (h : Tendsto (fun n => f n - oscillation n) atTop (𝓝 0))
    (hu : ∀ k, k ≤ u k) (he : ∀ᶠ k in atTop, oscillation (u k) = c) :
    Tendsto (fun k => f (u k)) atTop (𝓝 c) := by
  have ht : Tendsto u atTop atTop := tendsto_atTop_mono hu tendsto_id
  have hh := (h.comp ht).add_const c
  rw [zero_add] at hh
  apply hh.congr'
  filter_upwards [he] with k hk
  simp only [Function.comp_apply,hk,sub_add_cancel]

theorem band_zero {f : ℕ → ℝ} (h : Tendsto (fun n => f n - oscillation n) atTop (𝓝 0)) :
    Tendsto (fun k : ℕ => f (4*k)) atTop (𝓝 ((32/3:ℝ)^(1/4:ℝ)/2)) := by
  apply subsequence (u:=fun k => 4*k) h (by intro k; dsimp; omega)
  filter_upwards [eventually_gt_atTop (0:ℕ)] with k hk using oscillation_zero hk

theorem band_two {f : ℕ → ℝ} (h : Tendsto (fun n => f n - oscillation n) atTop (𝓝 0)) :
    Tendsto (fun k : ℕ => f (4*k+2)) atTop (𝓝 ((32/3:ℝ)^(1/4:ℝ))) :=
  subsequence (u:=fun k => 4*k+2) h (by intro k; dsimp; omega) (Eventually.of_forall oscillation_two)

theorem band_odd {f : ℕ → ℝ} (h : Tendsto (fun n => f n - oscillation n) atTop (𝓝 0)) :
    Tendsto (fun k : ℕ => f (2*k+1)) atTop (𝓝 0) :=
  subsequence (u:=fun k => 2*k+1) h (by intro k; dsimp; omega) (Eventually.of_forall oscillation_odd)

end
end A002956.SecondOrder
