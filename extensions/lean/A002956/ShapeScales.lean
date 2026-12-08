import A002956.ShapeStageBounds

namespace A002956.Shape
open Filter Descent
noncomputable section

theorem floor_power (n k : ℕ) {a b : ℝ} (hab : a*k=b) :
    (Sparse.cutoff a n)^k ≤ Sparse.cutoff b n := by
  apply Nat.le_floor
  rw [Nat.cast_pow,←hab,Real.rpow_mul_natCast (by positivity)]
  exact pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.floor_le (by positivity)) k

/-- Rounding the root down costs at most a factor of two after taking the full power. -/
theorem floor_upper {n : ℕ} (hb : 10000 ≤ Sparse.cutoff (1/128) n) :
    n ≤ 2*(Sparse.cutoff (1/128) n)^128 := by
  let t := Sparse.cutoff (1/128) n
  have ht : (10000:ℝ) ≤ t := by exact_mod_cast hb
  have hy : (n:ℝ)^(1/128:ℝ) < (t:ℝ)+1 := Nat.lt_floor_add_one _
  have hu : (n:ℝ)^(1/128:ℝ) ≤ (10001/10000:ℝ)*t := by linarith
  have hc := pow_le_pow_left₀ (by positivity) hu 128
  rw [← Real.rpow_mul_natCast (Nat.cast_nonneg n),
    show (1:ℝ)/128*↑(128:ℕ)=1 by norm_num,Real.rpow_one,mul_pow] at hc
  have hr : (10001/10000:ℝ)^128 ≤ 2 := by norm_num
  exact_mod_cast (hc.trans (mul_le_mul_of_nonneg_right hr (by positivity)))

set_option exponentiation.threshold 128 in
theorem numerics : ∀ᶠ n : ℕ in atTop, ∃ t : ℕ, Numerics n t := by
  filter_upwards [event_floor (by norm_num : (0:ℝ)<1/128) 10000,
    gap (by norm_num : (0:ℝ)<1/128) 1 (by decide)] with n hb hg
  let t := Sparse.cutoff (1/128) n
  refine ⟨t,hb,?_,?_,?_,?_,floor_upper hb,?_⟩
  · have h0 : Sparse.cutoff 0 n=1 := by simp [Sparse.cutoff]
    rw [h0,one_mul,mul_one] at hg
    exact (Nat.le_self_pow (by decide : 4≠0) _).trans hg
  · exact floor_power n 60 (by norm_num : (1/128:ℝ)*(60:ℕ)=1/2-4/128)
  · exact floor_power n 61 (by norm_num : (1/128:ℝ)*(61:ℕ)=1/2-3/128)
  · exact floor_power n 63 (by norm_num : (1/128:ℝ)*(63:ℕ)=1/2-1/128)
  · have he := floor_power n 128 (by norm_num : (1/128:ℝ)*(128:ℕ)=1)
    simpa only [Sparse.cutoff,Real.rpow_one,Nat.floor_natCast] using he

end
end A002956.Shape
