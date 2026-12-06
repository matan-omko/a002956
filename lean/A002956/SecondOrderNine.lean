import A002956.SecondOrderRelative

namespace A002956.SecondOrder
open Filter Topology Finset
noncomputable section

theorem weight_nine {n : ℕ} (hn : 0<n) :
    weight 9 n = if 9∣n then (if 27∣n then 69255/64 else 207765/128) else 0 := by
  have hc : prefactor 9 = 623295/64 := by
    unfold prefactor
    exact_mod_cast nine_constant
  have hm : weight 9 n = prefactor 9 * Power.w 9 n := by
    rw [weight,Power.w_pos_arg _ hn]
    split <;> ring
  have hp : Function.Periodic (Power.w 9) 27 := by
    apply (Power.w_periodic_iff (by decide : 0<9)).mpr
    rw [show 9=3^2 by decide, Power.rad, Nat.primeFactors_prime_pow (by decide) Nat.prime_three,
      prod_singleton]
    decide
  rw [hm,hc]
  by_cases h : 9∣n
  · rw [if_pos h, ← hp.map_mod_nat n]
    have hh : n%27=0 ∨ n%27=9 ∨ n%27=18 := by omega
    rcases hh with h'|h'|h' <;> rw [h'] <;> split_ifs <;> try omega
    all_goals
      norm_num [Power.w,show Nat.totient 9 = 6 by decide,show Nat.totient 18 = 6 by decide]
  · rw [if_neg h,Power.w_of_not_dvd h,mul_zero]

/-- Exact three-valued profile of the signed relative error after retaining
only the first eight elementary rows. -/
theorem ninth_profile :
    Tendsto (fun n : ℕ => (n:ℝ)^2 * ((actual n-earlier 9 n)/actual n)
      - (if 9∣n then (if 27∣n then 69255/64 else 207765/128) else 0))
      atTop (𝓝 0) := by
  apply (relative_weight (g:=9) (by decide)).congr'
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  rw [weight_nine hn,show colorOrder 9=(2:ℝ) by norm_num [colorOrder],Real.rpow_two]

/-- Both nonzero limits occur on explicit arithmetic progressions. -/
theorem ninth_progression (r : ℕ) (hr : r < 3) :
    Tendsto (fun k : ℕ => let n := 27*k+9*r
      (n:ℝ)^2 * ((actual n-earlier 9 n)/actual n))
      atTop (𝓝 (if r=0 then 69255/64 else 207765/128)) := by
  have ht : Tendsto (fun k : ℕ => 27*k+9*r) atTop atTop := by
    apply tendsto_atTop.2
    intro b
    filter_upwards [eventually_ge_atTop b] with k hk
    omega
  have h := (ninth_profile.comp ht).add_const (if r=0 then (69255:ℝ)/64 else 207765/128)
  rw [zero_add] at h
  apply h.congr'
  filter_upwards with k
  simp only [Function.comp_apply,if_pos (by omega : 9∣27*k+9*r),
    show 27∣27*k+9*r ↔ r=0 by omega,sub_add_cancel]

/-- On every sufficiently large multiple of 9 the eight-row sum undershoots
the exact count by a relative amount greater than 1082/n². -/
theorem ninth_lower :
    ∀ᶠ n : ℕ in atTop, 9∣n → 1082/(n:ℝ)^2 < (actual n-earlier 9 n)/actual n := by
  filter_upwards [ninth_profile.eventually (lt_mem_nhds (by norm_num : -(1:ℝ)/16<0)),
    eventually_gt_atTop (0:ℕ)] with n h hn
  intro hd
  rw [if_pos hd] at h
  rw [div_lt_iff₀ (by positivity : 0<(n:ℝ)^2),mul_comm]
  split at h <;> linarith

theorem ninth_necessary :
    ∀ᶠ n : ℕ in atTop, 9∣n → 1/(n:ℝ)^2 < relError (earlier 9) n := by
  filter_upwards [ninth_lower,eventually_gt_atTop (0:ℕ)] with n h hn
  intro hd
  have hp : 0<actual n := by unfold actual; exact_mod_cast a_pos hn
  exact (div_lt_div_of_pos_right (by norm_num : (1:ℝ)<1082) (by positivity : 0<(n:ℝ)^2)).trans
    ((h hd).trans_le (div_le_div_of_nonneg_right (le_abs_self _) hp.le))

/-- Eventually the strict target for the eight-row approximation holds
precisely off the multiples of nine. -/
theorem eight_target_iff :
    ∀ᶠ n : ℕ in atTop, relError (earlier 9) n < 1/(n:ℝ)^2 ↔ ¬9∣n := by
  obtain ⟨N,hN⟩ := asymptotic.2.2.2.1
  filter_upwards [ninth_necessary,eventually_ge_atTop N] with n h hn
  constructor
  · exact fun hlt hd => (not_lt_of_ge (h hd).le) hlt
  · intro hd
    have e : F n = earlier 9 n := by
      rw [split_rows (by decide : 9∈rows),show rows.filter (9 < ·) = ∅ by decide,
        sum_empty,formulaRow,if_neg hd,zero_add,add_zero]
    simpa only [relError,e] using hN n hn

theorem not_target_eight : ¬Target (earlier 9) := by
  rintro ⟨N,hN⟩
  obtain ⟨M,hM⟩ := eventually_atTop.1 ninth_necessary
  let n := 9*(M+N+1)
  exact (not_le_of_gt (hN n (by unfold n; omega)))
    (hM n (by unfold n; omega) (dvd_mul_right _ _)).le

end
end A002956.SecondOrder
