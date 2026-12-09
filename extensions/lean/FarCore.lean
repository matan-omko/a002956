import TiltDefs

/-! A uniform relative estimate on moving tails from two growth bounds. -/
noncomputable section
namespace Joint
open Real Filter
open scoped Topology

/-- A finite upper moment type on the m/√log m scale gives a coarse
bound on the input masses at every sufficiently large order. -/
theorem moments_coarse {x S : ℕ → ℝ} {L : ℝ} (hx : ∀ n, 0 ≤ x n) (hs : ∀ n, 0 ≤ S n)
    (hb : ∀ᶠ j : ℕ in atTop, BddAbove (Set.range (fun n => x n ^ j * S n)))
    (hr : Tendsto (fun j : ℕ => √(log (j:ℝ)) / j * Tilt.moment x S j ^ ((j:ℝ)⁻¹))
      atTop (𝓝 L)) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ᶠ j : ℕ in atTop, ∀ n, x n ^ j * S n ≤ (A * j)^j := by
  let A := max 1 (L+1)
  have ha : 1 ≤ A := le_max_left _ _
  have hla : L < A := (lt_add_one _).trans_le (le_max_right _ _)
  refine ⟨A,ha,?_⟩
  filter_upwards [hb, hr.eventually_lt_const hla, eventually_gt_atTop 0,
    (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop 1)]
    with j hbj hj hj0 hj1
  intro n
  have hv : x n ^ j * S n ≤ Tilt.moment x S j := le_csSup hbj (Set.mem_range_self n)
  have hn : 0 ≤ Tilt.moment x S j := (mul_nonneg (pow_nonneg (hx n) _) (hs n)).trans hv
  have hq : Tilt.moment x S j ^ ((j:ℝ)⁻¹) ≤ A * j := by
    apply (div_le_iff₀ (by positivity : 0 < (j:ℝ))).mp
    rw [div_mul_eq_mul_div,mul_comm] at hj
    apply le_trans _ hj.le
    exact div_le_div_of_nonneg_right
      (le_mul_of_one_le_right (by positivity) (Real.one_le_sqrt.mpr hj1)) (by positivity)
  have ht := pow_le_pow_left₀ (by positivity) hq j
  rw [Real.rpow_inv_natCast_pow hn hj0.ne'] at ht
  exact hv.trans ht

/-- At a sufficiently large fourth root, an order-2s moment controls
the positive part and an order-(s+1) remainder controls the discrepancy. -/
theorem far_point {s : ℕ} {x S C d : ℝ} (hs : 192 ≤ √(s:ℝ))
    (hc : 1 ≤ C) (hx : (4096*C^2)^s ≤ x) (hS : 0 ≤ S)
    (hm : x^(2*s) * S ≤ (C * ((2*s:ℕ):ℝ))^(2*s))
    (hd : |d * x - x^(s+1) * S| ≤ (C * √((s+1:ℕ):ℝ))^(s+1)) :
    |d| ≤ (1/2:ℝ)^s * (√(s:ℝ) / 48)^s := by
  have hs0 : 0 < s := by by_contra! h; norm_num [Nat.eq_zero_of_le_zero h] at hs
  have hc0 : 0 < C := zero_lt_one.trans_le hc
  have hx0 : 0 < x := (by positivity : 0 < (4096*C^2)^s).trans_le hx
  have hn : (s:ℝ) ≤ 2^s := by exact_mod_cast (Nat.lt_two_pow_self (n:=s)).le
  have hb : C * ((2*s:ℕ):ℝ) ≤ (4*C)^s := by
    push_cast
    calc
      _ = (2*C) * s := by ring
      _ ≤ (2*C)^s * 2^s := mul_le_mul (le_self_pow₀ (by linarith) hs0.ne') hn
        (by positivity) (by positivity)
      _ = _ := by rw [← mul_pow]; ring
  have hx' : (C * ((2*s:ℕ):ℝ))^2 ≤ x := by
    apply le_trans (pow_le_pow_left₀ (by positivity) hb 2)
    rw [← pow_mul, mul_comm s 2, pow_mul]
    exact (pow_le_pow_left₀ (by positivity) (by nlinarith : (4*C)^2 ≤ 4096*C^2) s).trans hx
  have hm' : x^s * S ≤ 1 := by
    rw [show x^(2*s) * S = x^s * (x^s*S) by rw [two_mul,pow_add,mul_assoc], pow_mul] at hm
    apply le_of_mul_le_mul_left _ (by positivity : 0 < x^s)
    rw [mul_one]
    exact hm.trans (pow_le_pow_left₀ (by positivity) hx' s)
  have hr : √((s+1:ℕ):ℝ) ≤ 2 * √(s:ℝ) := by
    rw [sqrt_le_iff]
    have hsq := sq_sqrt (show 0 ≤ (s:ℝ) by positivity)
    have h1 : 1 ≤ (s:ℝ) := by exact_mod_cast hs0
    push_cast
    exact ⟨by positivity,by nlinarith⟩
  have hr' : √((s+1:ℕ):ℝ) ≤ ((2*s:ℕ):ℝ) := by
    have h1 : 1 ≤ (s:ℝ) := by exact_mod_cast hs0
    rw [sqrt_le_iff]
    push_cast
    exact ⟨by positivity,by nlinarith⟩
  let q := √(s:ℝ)/192
  have hq : 1 ≤ q := by unfold q; linarith
  have hd' : |d * x - x^(s+1) * S| ≤ q^s * x := by
    apply hd.trans
    rw [pow_succ]
    calc
      _ ≤ (C * (2 * √(s:ℝ)))^s * (4*C)^s :=
        mul_le_mul (pow_le_pow_left₀ (by positivity)
          (mul_le_mul_of_nonneg_left hr hc0.le) s)
          ((mul_le_mul_of_nonneg_left hr' hc0.le).trans hb) (by positivity) (by positivity)
      _ ≤ q^s * (4096*C^2)^s := by
        rw [← mul_pow,← mul_pow]
        apply pow_le_pow_left₀ (by positivity)
        unfold q
        have hh : 0 ≤ C^2 * √(s:ℝ) := by positivity
        linarith
      _ ≤ _ := mul_le_mul_of_nonneg_left hx (pow_nonneg (zero_le_one.trans hq) _)
  have hδ : |d - x^s*S| ≤ q^s := by
    rw [pow_succ,show d*x - x^s*x*S = (d - x^s*S)*x by ring,abs_mul,abs_of_pos hx0] at hd'
    exact le_of_mul_le_mul_right hd' hx0
  have hu : |d| ≤ q^s + 1 := by
    have ht := abs_sub_le d (x^s*S) 0
    rw [sub_zero,sub_zero,abs_of_nonneg (mul_nonneg (pow_nonneg hx0.le _) hS)] at ht
    exact ht.trans (add_le_add hδ hm')
  rw [← mul_pow,show (1/2:ℝ) * (√(s:ℝ) / 48) = 2*q by unfold q; ring,mul_pow]
  have hp : (2:ℝ) ≤ 2^s := le_self_pow₀ (by norm_num) hs0.ne'
  linarith [mul_le_mul_of_nonneg_right hp (pow_nonneg (zero_le_one.trans hq) s), one_le_pow₀ hq (n:=s)]

end Joint
end
