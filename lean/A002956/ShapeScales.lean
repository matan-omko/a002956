import A002956.ShapeStageBounds

namespace A002956.Shape
open Filter Descent
noncomputable section

theorem floor_power (n k : ℕ) {a b : ℝ} (hab : a*k=b) :
    (Sparse.cutoff a n)^k ≤ Sparse.cutoff b n := by
  apply Nat.le_floor
  rw [Nat.cast_pow,←hab,Real.rpow_mul_natCast (by positivity)]
  exact pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.floor_le (by positivity)) k

theorem large_upper {k : ℕ} (hk : 0<k) {b : ℝ} (hab : 1/(k:ℝ)<b) :
    ∀ᶠ n : ℕ in atTop, n ≤ (Sparse.cutoff b n)^k := by
  filter_upwards [SieveRates.power_gap hab 2,eventually_gt_atTop (0:ℕ)] with n h hn
  have n1 : (1:ℝ)≤n := by exact_mod_cast hn
  have hk' : (0:ℝ)<k := by positivity
  have hn' : (0:ℝ)<n := by positivity
  have hx := Real.one_le_rpow n1 (show 0≤1/(k:ℝ) by positivity)
  have hy : (n:ℝ)^b < (Sparse.cutoff b n:ℝ)+1 := Nat.lt_floor_add_one _
  have hu : (n:ℝ)^(1/(k:ℝ)) ≤ Sparse.cutoff b n := by linarith
  have hc := pow_le_pow_left₀ (by positivity) hu k
  rw [← Real.rpow_mul_natCast hn'.le,div_mul_cancel₀ _ hk'.ne',Real.rpow_one] at hc
  exact_mod_cast hc

set_option exponentiation.threshold 100001 in
theorem numerics : ∀ᶠ n : ℕ in atTop, ∃ t : ℕ, Numerics n t := by
  filter_upwards [event_floor (by norm_num : (0:ℝ)<1/100000) 10000,
    gap (by norm_num : (0:ℝ)<1/100000) 1 (by decide),
    large_upper (k:=100001) (by decide) (by norm_num : 1/((100001:ℕ):ℝ)<1/100000)]
    with n hb hg hu
  let t := Sparse.cutoff (1/100000) n
  refine ⟨t,hb,?_,?_,?_,?_,hu,?_⟩
  · have h0 : Sparse.cutoff 0 n=1 := by simp [Sparse.cutoff]
    rw [h0,one_mul,mul_one] at hg
    exact (Nat.le_self_pow (by decide : 4≠0) _).trans hg
  · exact floor_power n 49996 (by norm_num : (1/100000:ℝ)*(49996:ℕ)=1/2-4/100000)
  · exact floor_power n 49997 (by norm_num : (1/100000:ℝ)*(49997:ℕ)=1/2-3/100000)
  · exact floor_power n 49999 (by norm_num : (1/100000:ℝ)*(49999:ℕ)=1/2-1/100000)
  · have he := floor_power n 100000 (by norm_num : (1/100000:ℝ)*(100000:ℕ)=1)
    simpa only [Sparse.cutoff,Real.rpow_one,Nat.floor_natCast] using he

end
end A002956.Shape
