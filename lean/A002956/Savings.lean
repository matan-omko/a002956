import A002956.Parameters
namespace A002956.SieveRates
open Filter Asymptotics Finset Elementary Descent Euler LiftedParts Real
noncomputable section

theorem small_card {g q : ℕ} (hq : 0<q) (J : ℕ) :
    (smallTypes (g*q) q J).card ≤ g*J := by
  have h := sum_types (g:=g) hq (fun j => if j≤J then (1:ℝ) else 0)
  have hs : ((range q).filter (fun j => j+1≤J)).card ≤ J := by
    apply le_trans _ (card_range J).le
    apply card_le_card
    exact fun j hj => mem_range.mpr (mem_filter.mp hj).2
  simp only [← sum_filter,sum_const,nsmul_eq_mul,mul_one] at h
  have hr : ((smallTypes (g*q) q J).card:ℝ) ≤ (g:ℝ)*J := by
    rw [smallTypes,h]
    gcongr
  exact_mod_cast hr

theorem missing {N r J D : ℕ} {u : ℝ} (hu : 0<u) (hn : N≤D*r)
    (he : (2:ℝ)^D*(u*J)≤exp (-1)) :
    (N.choose r:ℝ)*(1-exp (-u)^J)^r ≤ exp (-(r:ℝ)) := by
  have hchoose : N.choose r ≤ 2^N := by
    by_cases hp : 0<N
    · exact (Nat.choose_le_two_pow N r hp).le
    · have heq : N=0 := by omega
      subst N
      cases r <;> simp
  have hb : (N.choose r:ℝ)≤(2:ℝ)^(D*r) := by
    exact_mod_cast hchoose.trans (Nat.pow_le_pow_right (by decide : 0<2) hn)
  have hp : 0≤1-exp (-u)^J :=
    sub_nonneg.mpr (pow_le_one₀ (exp_pos _).le (exp_le_one_iff.mpr (by linarith)))
  have hi : 1-exp (-u)^J ≤ u*J := by
    rw [← exp_nat_mul]
    linarith [Real.add_one_le_exp ((J:ℝ)* (-u))]
  calc
    _ ≤ (2:ℝ)^(D*r)*(u*J)^r := by gcongr
    _ = ((2:ℝ)^D*(u*J))^r := by rw [pow_mul,← mul_pow]
    _ ≤ exp (-1)^r := by gcongr
    _ = _ := by rw [← exp_nat_mul]; ring_nf

theorem long {n q C : ℕ} {u : ℝ} (hu : 0<u) :
    (∑ i ∈ longTypes n q C, exp (-u)^size q i) ≤ n * exp (-(u*C)) := by
  have h : (longTypes n q C).card ≤ n := by
    simpa using card_filter_le (univ : Finset (Fin n)) (fun i => C<size q i)
  calc
    _ ≤ ∑ _i ∈ longTypes n q C, exp (-(u*C)) := by
      apply sum_le_sum
      intro i hi
      rw [← exp_nat_mul,mul_neg,mul_comm,exp_le_exp,neg_le_neg_iff]
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast (mem_filter.mp hi).2.le) hu.le
    _ ≤ _ := by rw [sum_const,nsmul_eq_mul]; gcongr

theorem base_small (g : ℕ) :
    ∀ᶠ n : ℕ in atTop, (2:ℝ)^(4*g)*(t n g*↑(4*k n^2 : ℕ)) ≤ exp (-1) := by
  let D := (2:ℝ)^(4*g)*(c/2*g)*4
  have hc := c_pos
  filter_upwards [power_gap (by norm_num : (9/50:ℝ)*(2:ℕ)<1/2) (D/exp (-1)),
    eventually_gt_atTop (0:ℕ)] with n h hn
  rw [rpow_mul_natCast (by positivity),← sqrt_eq_rpow,div_mul_eq_mul_div,
    div_le_iff₀ (exp_pos _)] at h
  rw [t,Nat.cast_mul,Nat.cast_pow,div_mul_eq_mul_div,← mul_div_assoc,
    div_le_iff₀ (by positivity)]
  calc
    _ = D*(k n:ℝ)^2 := by unfold D; norm_num; ring
    _ ≤ D*((n:ℝ)^(9/50:ℝ))^2 := by unfold D; gcongr; exact k_le _
    _ ≤ _ := h.trans_eq (mul_comm _ _)

theorem deep (g : ℕ) (hg : 0<g) :
    ∀ᶠ n : ℕ in atTop, 6*log n ≤ t n g*↑(k n^3) ∧ 6*log n ≤ ↑(k n^2) := by
  have hc := c_pos
  let D : ℝ := c/2*g
  have hd : 0<D := by unfold D; positivity
  filter_upwards [k_lower,eventually_gt_atTop (0:ℕ),
    log_gap (by norm_num : (0:ℝ)<9/50*(3:ℕ)-1/2) (show 0<D/48 by positivity),
    log_gap (by norm_num : (0:ℝ)<9/50*(2:ℕ)) (by norm_num : (0:ℝ)<1/24)]
    with n hk hn hl hr
  rw [rpow_sub (by positivity),rpow_mul_natCast (by positivity),← sqrt_eq_rpow] at hl
  rw [rpow_mul_natCast (by positivity)] at hr
  rw [Nat.cast_pow,Nat.cast_pow]
  constructor
  · calc
      _ ≤ 6*(D/48*(((n:ℝ)^(9/50:ℝ))^3/√n)) := by linarith
      _ = t n g * ((n:ℝ)^(9/50:ℝ)/2)^3 := by unfold t D; ring
      _ ≤ _ := by have := t_pos hn hg; gcongr; exact hk.1
  · have hh := pow_le_pow_left₀ (by positivity) hk.1 2
    nlinarith

end
end A002956.SieveRates
