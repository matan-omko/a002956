import A002956.Support

namespace A002956.Descent
open Filter Topology Asymptotics Sparse
noncomputable section

def logConstant : ℝ := 36*(2/Real.log 2)^4

theorem limit_le {d m : ℕ} (hd : 1≤d) (hm : 1≤m) :
    supportLimit d m ≤ 6*d^4*m := by
  have h1 : 1 ≤ d^4*m := Nat.mul_pos (Nat.pow_pos hd) hm
  have h2 : d ≤ d^4*m := (Nat.le_self_pow (by decide : 4≠0) d).trans
    (Nat.le_mul_of_pos_right _ hm)
  have h3 : d^2*m ≤ d^4*m := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hd (by decide))
  unfold supportLimit
  nlinarith

/-- Explicit bounds for the actual count, with no asymptotic inputs. -/
theorem log_bounds {n : ℕ} (hn : 16≤n) :
    Real.log 2/2 * Real.sqrt n ≤ Real.log (actual n) ∧
    Real.log (actual n) ≤ logConstant * Real.sqrt n * (Real.log n)^5 := by
  have np : 0<n := by omega
  have h2 : 0<Real.log 2 := Real.log_pos (by norm_num)
  have hl : 0<Real.log n := Real.log_pos (by exact_mod_cast (show 1<n by omega))
  have hs : 4≤Nat.sqrt n := Nat.le_sqrt.mpr hn
  have hp : 0<actual n := by unfold actual; exact_mod_cast a_pos np
  constructor
  · let k := Nat.sqrt n-1
    have kn : k+1<n := by
      dsimp [k]
      rw [Nat.sub_add_cancel (by omega)]
      exact Nat.sqrt_lt_self (by omega)
    have ks : k*(k+1)≤n := by
      dsimp [k]
      rw [Nat.sub_add_cancel (by omega)]
      exact (Nat.mul_le_mul_right _ (Nat.sub_le _ _)).trans (Nat.sqrt_le n)
    have lb : (2:ℝ)^k ≤ actual n := by
      unfold actual
      exact_mod_cast (many_parts kn ks).trans (partitions_one_le np)
    have hhigh : Real.sqrt n ≤ (Nat.sqrt n:ℝ)+1 :=
      Real.sqrt_le_iff.mpr ⟨by positivity,by exact_mod_cast (Nat.lt_succ_sqrt' n).le⟩
    have hhalf : Real.sqrt n/2 ≤ (k:ℝ) := by
      have h4 : (4:ℝ)≤Nat.sqrt n := by exact_mod_cast hs
      rw [show (k:ℝ) = (Nat.sqrt n:ℝ)-1 by unfold k; rw [Nat.cast_sub (by omega),Nat.cast_one]]
      linarith
    apply le_trans _ (Real.log_le_log (by positivity) lb)
    rw [Real.log_pow]
    linarith [mul_le_mul_of_nonneg_right hhalf h2.le]
  · let m := Nat.sqrt n+1
    have hm : 1≤m := Nat.succ_pos _
    have sq : n≤m*m := by simpa [m,sq] using (Nat.lt_succ_sqrt' n).le
    have ub : actual n ≤ (n:ℝ)^(3*supportLimit (rounds n) m) := by
      unfold actual
      exact_mod_cast count_bound (by omega : 2≤n) (rounds_ok n) sq
    have hlim : (supportLimit (rounds n) m:ℝ) ≤ 6*(rounds n:ℝ)^4*(m:ℝ) := by
      exact_mod_cast limit_le (Nat.succ_pos (Nat.log 2 n)) hm
    have hm' : (m:ℝ) ≤ 2*Real.sqrt n := by
      have h : (Nat.sqrt n:ℝ) ≤ Real.sqrt n :=
        Real.le_sqrt_of_sq_le (by exact_mod_cast Nat.sqrt_le' n)
      have h4 : (4:ℝ)≤Nat.sqrt n := by exact_mod_cast hs
      unfold m
      push_cast
      linarith
    apply (Real.log_le_log hp ub).trans
    rw [Real.log_pow]
    push_cast
    calc
      _ ≤ 3*(6*(rounds n:ℝ)^4*(m:ℝ))*Real.log n := by gcongr
      _ ≤ 3*(6*((2/Real.log 2)*Real.log n)^4*(2*Real.sqrt n))*Real.log n := by
        gcongr
        exact rounds_le (by omega)
      _ = _ := by unfold logConstant; ring

/-- The logarithmic growth exponent of A002956 is one half. -/
theorem order :
    Tendsto (fun n : ℕ => Real.log (Real.log (actual n)) / Real.log n) atTop (𝓝 (1/2:ℝ)) := by
  have hl : Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hll : Tendsto (fun n : ℕ => Real.log (Real.log n)/Real.log n) atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp hl
  have half : Tendsto (fun _ : ℕ => (1/2:ℝ)) atTop (𝓝 (1/2:ℝ)) := tendsto_const_nhds
  have lo : Tendsto (fun n : ℕ => 1/2 + Real.log (Real.log 2/2)/Real.log n)
      atTop (𝓝 (1/2:ℝ)) := by
    simpa only [add_zero] using half.add (hl.const_div_atTop (Real.log (Real.log 2/2)))
  have hi : Tendsto (fun n : ℕ => 1/2 + Real.log logConstant/Real.log n +
      5*(Real.log (Real.log n)/Real.log n)) atTop (𝓝 (1/2:ℝ)) := by
    simpa only [add_zero,mul_zero] using
      (half.add (hl.const_div_atTop (Real.log logConstant))).add (hll.const_mul 5)
  have l2 : 0<Real.log 2 := Real.log_pos (by norm_num)
  have cp : 0<logConstant := by unfold logConstant; positivity
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' lo hi
  · filter_upwards [eventually_ge_atTop (16:ℕ)] with n hn
    have np : 0<n := by omega
    have lp : 0<Real.log n := Real.log_pos (by exact_mod_cast (show 1<n by omega))
    have h := Real.log_le_log (by positivity) (log_bounds hn).1
    rw [Real.log_mul (by positivity) (by positivity),Real.log_sqrt (by positivity)] at h
    apply le_trans _ (div_le_div_of_nonneg_right h lp.le)
    exact le_of_eq (by field_simp; ring)
  · filter_upwards [eventually_ge_atTop (16:ℕ)] with n hn
    have np : 0<n := by omega
    have lp : 0<Real.log n := Real.log_pos (by exact_mod_cast (show 1<n by omega))
    have h := Real.log_le_log (lt_of_lt_of_le (by positivity) (log_bounds hn).1) (log_bounds hn).2
    rw [Real.log_mul (by positivity) (by positivity),Real.log_mul (by positivity) (by positivity),
      Real.log_sqrt (by positivity),Real.log_pow] at h
    apply (div_le_div_of_nonneg_right h lp.le).trans
    exact le_of_eq (by push_cast; field_simp; ring)

end
end A002956.Descent
