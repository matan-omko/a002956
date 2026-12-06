import A002956.Conclusion
import A002956.Order

namespace A002956.Shape
open Records Near Descent Finset Filter Asymptotics
noncomputable section

/-- The manuscript's cutoff m admits an integer balancing rule. No
auxiliary estimate for the size of the vertical kernel is needed. -/
theorem balance {lo g m : ℕ} (hg : 0<g) (h : lo*g≤m^2) :
    ((m/g+1)-1)*g + lo/(m/g+1) ≤ 2*m := by
  have h1 : m<g*(m/g+1) := Nat.lt_mul_div_succ m hg
  have h2 : lo≤m*(m/g+1) := by
    apply Nat.le_of_mul_le_mul_right _ hg
    calc
      _ ≤ m^2 := h
      _ ≤ m*(g*(m/g+1)) := by rw [sq]; exact Nat.mul_le_mul_left _ h1.le
      _ = _ := by ring
  have h3 := Nat.div_le_of_le_mul (h2.trans_eq (mul_comm _ _))
  rw [Nat.add_sub_cancel]
  have h4 := Nat.div_mul_le_self m g
  omega

/-- One polynomial budget pays for the exception list, small negatives,
large negatives and the kernel labels. -/
theorem payment {lo g m n : ℕ} (hg : 0<g) (hm : 0<m) (gn : g≤n)
    (hl : 0<lo) (h : lo*g≤m^2) :
    budgetLabels m (rounds n) + (((m/g+1)-1)*g + lo/(m/g+1)) +
      supportLimit (rounds g) (Nat.sqrt g+1) ≤ 17*(rounds n)^4*m := by
  have hs : Nat.sqrt g ≤ m := by
    have he := (Nat.le_mul_of_pos_left g hl).trans h
    nlinarith [Nat.sqrt_le' g]
  have hd : rounds g ≤ rounds n := Nat.succ_le_succ (Nat.log_mono_right gn)
  have hd1 : 1≤rounds n := Nat.succ_pos _
  have hd2 : 1≤rounds g := Nat.succ_pos _
  have hd4 : 1≤rounds n^4 := Nat.pow_pos hd1
  have hm4 : m≤rounds n^4*m := Nat.le_mul_of_pos_left _ hd4
  have hk : supportLimit (rounds g) (Nat.sqrt g+1) ≤ 12*(rounds n)^4*m := by
    apply (limit_le hd2 (Nat.succ_pos _)).trans
    calc
      _ ≤ 6*(rounds n)^4*(2*m) := by gcongr; omega
      _ = _ := by ring
  have hb : budgetLabels m (rounds n) ≤ 3*(rounds n)^4*m := by
    have hu := Nat.mul_le_mul_right m (Nat.pow_le_pow_right hd1 (show 3≤4 by decide))
    unfold budgetLabels
    linarith
  linarith [balance hg h]

/-- Any fixed multiple of log^4 n times the smaller cutoff is absorbed
by the larger cutoff, with both integer roundings retained. -/
theorem gap {a b : ℝ} (hab : a<b) (k : ℕ) (hk : 0<k) :
    ∀ᶠ n : ℕ in atTop, k*(rounds n)^4*Sparse.cutoff a n ≤ Sparse.cutoff b n := by
  let A := 2/Real.log 2
  have ha : 0<A := by unfold A; exact div_pos (by norm_num) (Real.log_pos (by norm_num))
  have he : 0<(1:ℝ)/(k*A^4) := by positivity
  have sm := (isLittleO_log_rpow_rpow_atTop 4 (sub_pos.mpr hab)).comp_tendsto
    (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [sm.bound he,eventually_ge_atTop (2:ℕ)] with n hs hn
  have np : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
  have dl : (rounds n:ℝ) ≤ A*Real.log n := rounds_le hn
  have ml : (Sparse.cutoff a n:ℝ) ≤ (n:ℝ)^a := Nat.floor_le (by positivity)
  change ‖Real.log n ^ (4:ℝ)‖ ≤ 1/(k*A^4) * ‖(n:ℝ)^(b-a)‖ at hs
  have hlog := Real.log_nonneg (show (1:ℝ)≤n by exact_mod_cast (show 1≤n by omega))
  rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (by positivity),
    abs_of_nonneg (by positivity),show (4:ℝ) = ((4:ℕ):ℝ) by norm_num,Real.rpow_natCast] at hs
  apply Nat.le_floor
  push_cast
  calc
    _ ≤ (k:ℝ)*(A*Real.log n)^4*(n:ℝ)^a := by gcongr
    _ = (k*A^4)*(n:ℝ)^a*(Real.log n)^4 := by ring
    _ ≤ (k*A^4)*(n:ℝ)^a*(1/(k*A^4)*(n:ℝ)^(b-a)) :=
      mul_le_mul_of_nonneg_left hs (by positivity)
    _ = _ := by rw [Real.rpow_sub np]; field_simp

theorem budget :
    ∀ᶠ n : ℕ in atTop, 17*(rounds n)^4*SieveRates.cutoff n ≤ SieveRates.scrap n :=
  gap (by norm_num : (1/2-3/100000:ℝ)<1/2-1/100000) _ (by decide)

end
end A002956.Shape
