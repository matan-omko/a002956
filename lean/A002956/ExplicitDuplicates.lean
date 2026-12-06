import A002956.ExplicitDescent

namespace A002956.Explicit
open Real Elementary SieveRates Euler LiftedParts Descent Finset Deep.Saving
noncomputable section
variable {n g b : ℕ}

private theorem small (h : Large n) (hg : g≤9) :
    (2:ℝ)^(4*g)*(t n g*↑(4*k n^2 : ℕ)) ≤ exp (-1) := by
  let D := (2:ℝ)^(4*g)*(c/2*g)*4
  have hc := c_pos
  have hn := h.pos
  have hp : (2:ℝ)^(4*g) ≤ 2^36 := pow_le_pow_right₀ (by norm_num) (by omega)
  have hd : D/exp (-1) ≤ 10^20 := by
    rw [exp_neg,div_inv_eq_mul]
    have h9 : (g:ℝ) ≤ 9 := by exact_mod_cast hg
    calc
      _ ≤ (2:ℝ)^36*(4/2*9)*4*3 := by
        unfold D
        have h4 := constants.2
        have he : exp 1 ≤ 3 := by linarith [exp_one_lt_d9]
        gcongr
      _ ≤ _ := by norm_num
  have h := gap h (a:=(9/50)*(2:ℕ)) (b:=1/2) (by norm_num) hd
  rw [rpow_mul_natCast (by positivity),← sqrt_eq_rpow,div_mul_eq_mul_div,
    div_le_iff₀ (exp_pos _)] at h
  rw [t,Nat.cast_mul,Nat.cast_pow,div_mul_eq_mul_div,← mul_div_assoc,
    div_le_iff₀ (by positivity)]
  calc
    _ = D*(k n:ℝ)^2 := by unfold D; norm_num; ring
    _ ≤ D*((n:ℝ)^(9/50:ℝ))^2 := by unfold D; gcongr; exact k_le _
    _ ≤ _ := h.trans_eq (mul_comm _ _)


private theorem windows (h : Large n) (hg : 0<g) :
    (↑(8:ℕ):ℝ)*log n ≤ t n g*↑(k n^3) ∧ (↑(8:ℕ):ℝ)*log n ≤ ↑(k n^2) := by
  have hn := Nat.cast_pos.mp h.pos
  have hk : (n:ℝ)^(9/50:ℝ)/2 ≤ k n := by
    have hf : (n:ℝ)^(9/50:ℝ) < k n + (1:ℝ) := Nat.lt_floor_add_one _
    linarith [power h (a:=9/50) (C:=2) (by norm_num) (by norm_num)]
  let D : ℝ := c/2*g
  have hd : 1/2 ≤ D := by
    have hh : (1:ℝ) ≤ g := by exact_mod_cast hg
    unfold D
    nlinarith [constants.1]
  have hl : log (n:ℝ) ≤ D/(8*↑(8:ℕ))*(n:ℝ)^((9/50:ℝ)*(3:ℕ)-1/2) := by
    have he := (log_bound h).trans (rpow_le_rpow_of_exponent_le h.one
      (by norm_num : (1:ℝ)/1000000 ≤ 9/50*(3:ℕ)-1/2))
    push_cast
    apply le_trans _ (mul_le_mul_of_nonneg_right (by linarith : (1:ℝ)/128 ≤ D/(8*8))
      (by positivity))
    linarith [log_nonneg h.one]
  have hr : log (n:ℝ) ≤ (1:ℝ)/(4*↑(8:ℕ))*(n:ℝ)^((9/50:ℝ)*(2:ℕ)) := by
    have he := (log_bound h).trans (rpow_le_rpow_of_exponent_le h.one
      (by norm_num : (1:ℝ)/1000000 ≤ 9/50*(2:ℕ)))
    push_cast
    linarith [log_nonneg h.one]
  have hp : (0:ℝ) < ↑(8:ℕ) := by norm_num
  rw [rpow_sub (by positivity),rpow_mul_natCast (by positivity),← sqrt_eq_rpow] at hl
  rw [rpow_mul_natCast (by positivity)] at hr
  rw [Nat.cast_pow,Nat.cast_pow]
  constructor
  · calc
      _ ≤ (↑(8:ℕ):ℝ)*(D/(8*↑(8:ℕ))*(((n:ℝ)^(9/50:ℝ))^3/√n)) := mul_le_mul_of_nonneg_left hl hp.le
      _ = t n g * ((n:ℝ)^(9/50:ℝ)/2)^3 := by unfold t D; field_simp; ring
      _ ≤ _ := by have := t_pos hn hg; gcongr
  · calc
      _ ≤ (↑(8:ℕ):ℝ)*((1:ℝ)/(4*↑(8:ℕ))*((n:ℝ)^(9/50:ℝ))^2) := mul_le_mul_of_nonneg_left hr hp.le
      _ = ((n:ℝ)^(9/50:ℝ)/2)^2 := by field_simp; ring
      _ ≤ _ := pow_le_pow_left₀ (by positivity) hk _


private theorem single (h : Large n) (hg : 0<g) (hg9 : g≤9) (_hb9 : b≤9) :
    ‖part g b n‖ ≤ (2*((Nat.card (KernelCode g)*partitions g b:ℕ):ℝ)*excess g b) *
      ‖Z n/(n:ℝ)^6‖ := by
  have hsmall := small h hg9
  have hdeep := windows h hg
  have hn := Nat.cast_pos.mp h.pos
  let A := ((Nat.card (KernelCode g) * partitions g b : ℕ):ℝ)
  have ha : 0≤A := by unfold A; positivity
  have he : 0<excess g b := exp_pos _
  by_cases hd : g∣n
  · obtain ⟨q,rfl⟩ := hd
    have hq : 0<q := Nat.pos_of_mul_pos_left hn
    let n := g*q
    let r := k n^2
    let u := t n g
    let X := radius n g
    let M := (smallTypes n q (4*r)).card
    let B := (M.choose r:ℝ)*(1-X^(4*r))^r
    let L := ∑ i ∈ longTypes n q (k n^3), X^size q i
    let P := productAt g q u / X ^ (q+b)
    have ht : 0<u := t_pos hn hg
    have hx : 0<X := (radius_mem hn hg).1
    have hB : 0≤B := by
      have hh : 0≤1-X^(4*r) := sub_nonneg.mpr
        (pow_le_one₀ hx.le (radius_mem hn hg).2.le)
      unfold B
      positivity
    have hL : 0≤L := sum_nonneg (fun _ _ => by positivity)
    have hP : 0≤P := (div_pos (product_pos hq ht) (pow_pos hx _)).le
    have hM : M≤4*g*r := (small_card hq (4*r)).trans_eq (by ring)
    have hb : B ≤ 1/(n:ℝ)^(6+2) := (missing ht hM hsmall).trans (exp_estimate hn hdeep.2)
    have hl : L ≤ n*(1/(n:ℝ)^(6+2)) := (long ht).trans
      (mul_le_mul_of_nonneg_left (exp_estimate hn hdeep.1) (Nat.cast_nonneg _))
    have hp : P≤Z n*excess g b := shift_bound hg hq b
    have hv : (q.totient:ℝ)≤n := by
      exact_mod_cast (Nat.totient_le q).trans (Nat.le_mul_of_pos_left q hg)
    have hn1 : (1:ℝ)≤n := by exact_mod_cast hn
    have hn' : (0:ℝ)<n := by linarith
    have hab : B+L ≤ 2*n*(1/(n:ℝ)^(6+2)) := by
      linarith [mul_le_mul_of_nonneg_right hn1 (by positivity : 0≤1/(n:ℝ)^(6+2))]
    have hz := zpos n
    rw [part,if_pos (dvd_mul_right g q),Nat.mul_div_cancel_left _ hg,rowSieve,sieveBound,
      mul_div_assoc]
    change ‖(q.totient:ℝ)*(A*((B+L)*P))‖ ≤ 2*A*excess g b*‖Z n/(n:ℝ)^6‖
    rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (by positivity),abs_of_nonneg (by positivity)]
    calc
      _ ≤ (n:ℝ)*(A*((2*n*(1/(n:ℝ)^(6+2)))*(Z n*excess g b))) := by gcongr
      _ = _ := by rw [pow_add (n:ℝ) 6 2]; field_simp; ring
  · rw [part,if_neg hd,norm_zero]; positivity


theorem duplicate_part (h : Large n) (hg : 0<g) (hg9 : g≤9) (hb9 : b≤9) :
    part g b n ≤ Z n/(n:ℝ)^5 := by
  have h9 : (g:ℝ) ≤ 9 := by exact_mod_cast hg9
  have b9 : (b:ℝ) ≤ 9 := by exact_mod_cast hb9
  have hn := h.pos
  have hz := zpos n
  have hh : (Nat.card (KernelCode g):ℝ) ≤ exp 100 := by
    have h4 : (Nat.card (KernelCode g):ℝ) ≤ (4:ℝ)^9 := by
      exact_mod_cast (kernel_card g).trans (Nat.pow_le_pow_right (by decide) hg9)
    apply h4.trans
    rw [← log_le_iff_le_exp (by positivity),log_pow]
    push_cast
    linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<4)]
  have hj : (partitions g b:ℝ) ≤ exp 100 := by
    apply (coefficient_simple hg b).trans
    apply exp_le_exp.mpr
    have hs : √(↑(g*b):ℝ) ≤ 9 := sqrt_le_iff.mpr
      ⟨by norm_num,by exact_mod_cast (show g*b≤9^2 by nlinarith)⟩
    exact (mul_le_mul constants.2 hs (sqrt_nonneg _) (by norm_num)).trans (by norm_num)
  have he : excess g b ≤ exp 200 := by
    apply exp_le_exp.mpr
    have hc := c_pos
    have h4 := constants.2
    exact le_trans (b:=(9:ℝ)*(4/2*9)) (by gcongr) (by norm_num)
  have kc : 2*((Nat.card (KernelCode g)*partitions g b:ℕ):ℝ)*excess g b ≤ n := by
    rw [Nat.cast_mul]
    have hx : (2:ℝ) ≤ exp 1 := by linarith [add_one_le_exp 1]
    have hp : 0 < excess g b := exp_pos _
    calc
      _ ≤ exp 1*(exp 100*exp 100)*exp 200 := by gcongr
      _ ≤ n := by
        rw [← exp_add,← exp_add,← exp_add,← le_log_iff_exp_le hn]
        unfold Large at h; linarith
  have ht := single h hg hg9 hb9
  rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (by positivity : 0≤Z n/(n:ℝ)^6)] at ht
  apply ((le_abs_self _).trans ht).trans
  apply (mul_le_mul_of_nonneg_right kc (by positivity : 0≤Z n/(n:ℝ)^6)).trans_eq
  field_simp; ring

theorem duplicates (h : Large n) :
    Deep.duplicateBound 9 n (4*k n^2) (k n^3) (k n^2) (radius n) ≤ Z n/(n:ℝ)^4 := by
  have eq (n : ℕ) : Deep.duplicateBound 9 n (4*k n^2) (k n^3) (k n^2) (radius n) =
      ∑ g ∈ Icc 1 9, ∑ b : Deep.kept 9 g, part g b.val n := by
    unfold Deep.duplicateBound
    rw [sum_coe_sort (Deep.divisors 9 n) (fun g => ((n/g).totient:ℝ) *
      ∑ b : Deep.kept 9 g, rowSieve g (n/g) b.val (4*k n^2) (k n^3) (k n^2) (radius n g)),
      Deep.divisors,sum_filter]
    apply sum_congr rfl
    intro g _
    by_cases h : g∣n <;> simp [part,h,mul_sum]

  rw [eq]
  have hz := zpos n
  have hn := h.pos
  have he : (81:ℝ) ≤ n := by
    have := power h (a:=1) (C:=81) (by norm_num) (by norm_num)
    rwa [rpow_one] at this
  let u := Z n/(n:ℝ)^5
  have hu : 0 ≤ u := by unfold u; positivity
  have row (g : ℕ) (hg : g∈Icc 1 9) : (∑ b : Deep.kept 9 g, part g b.val n) ≤ 9*u := by
    have hc : (Deep.kept 9 g).card ≤ 9 :=
      (card_le_card (filter_subset _ (range 9))).trans_eq (card_range _)
    apply le_trans _ (mul_le_mul_of_nonneg_right (by exact_mod_cast hc :
      (↑(Deep.kept 9 g).card:ℝ)≤9) hu)
    rw [← Fintype.card_coe,← card_univ,← nsmul_eq_mul,← sum_const]
    exact sum_le_sum fun b _ => duplicate_part h (mem_Icc.mp hg).1 (mem_Icc.mp hg).2
      (Deep.keep_bounds (Deep.mem_kept.mp b.property)).2.le
  apply (sum_le_sum row).trans
  rw [sum_const,nsmul_eq_mul,show (Icc 1 9 : Finset ℕ).card=9 by decide]
  push_cast
  apply le_trans (b:=(n:ℝ)*u) (by nlinarith)
  unfold u
  exact le_of_eq (by field_simp; ring)

end
end A002956.Explicit
