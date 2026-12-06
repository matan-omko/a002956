import A002956.QuantUniform

namespace A002956.Low
open Elementary Real Descent
noncomputable section
variable {n g q m : ℕ}

theorem log_q (h : (2000:ℝ) ≤ log n) : 10^210 ≤ n := by
  have hn : 0 < (n:ℝ) := by
    have := (log_pos_iff (Nat.cast_nonneg n)).mp (show 0 < log (n:ℝ) by linarith)
    linarith
  have h1 : (10:ℝ)^210 ≤ n := by
    rw [←log_le_log_iff (by positivity) hn,log_pow]
    push_cast
    linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<10)]
  exact_mod_cast h1

private theorem sqrt_big (hq : 10^210 ≤ q) : (10:ℝ)^100 ≤ √q := by
  rw [le_sqrt (by positivity) (Nat.cast_nonneg q)]
  exact_mod_cast (show (10^100)^2 ≤ q from le_trans (by norm_num) hq)

theorem x_lower (hb : 10^210 ≤ q) (eq : n=g*q) (hg : 0<g) (hi : g≤41600000) (hm : q≤m) :
    √n ≤ X g m := by
  have hgm : (g:ℝ) ≤ m := by exact_mod_cast ((show g ≤ q by omega)).trans hm
  have hqm : (q:ℝ) ≤ m := by exact_mod_cast hm
  have hT : 9*(q:ℝ) ≤ T g m := by unfold T; linarith
  have hh : 9*(n:ℝ) ≤ g*T g m := by
    rw [eq,Nat.cast_mul,mul_left_comm]
    exact mul_le_mul_of_nonneg_left hT (by positivity)
  have hs := sqrt_le_sqrt hh
  rw [sqrt_mul (by norm_num : (0:ℝ)≤9),show √9 = 3 by
    rw [show (9:ℝ)=3^2 by norm_num,sqrt_sq (by norm_num)]] at hs
  unfold X
  linarith [mul_le_mul_of_nonneg_right Real.two_le_pi (sqrt_nonneg ((g:ℝ)*T g m))]

theorem x_upper (hb : 10^210 ≤ q) (eq : n=g*q) (hg : 0<g) (hi : g≤41600000) (hm : q≤m)
    (hs : (m:ℝ)≤q+2000*√q) : X g m ≤ 8000 * (g:ℝ) + c*√n := by
  have hg1 : (1:ℝ) ≤ g := by exact_mod_cast hg
  have hsg : √g ≤ (g:ℝ) := sqrt_le_iff.mpr ⟨by positivity,by nlinarith only [hg1]⟩
  have hsm : √m ≤ √q + 2000 := by
    apply sqrt_le_iff.mpr
    refine ⟨by positivity,?_⟩
    nlinarith only [hs, sq_sqrt (Nat.cast_nonneg (α:=ℝ) q),sqrt_nonneg (q:ℝ)]
  apply (exp_window hg (((show g ≤ q by omega)).trans hm)).1.trans
  rw [eq,Nat.cast_mul,sqrt_mul (Nat.cast_nonneg g),sqrt_mul (Nat.cast_nonneg g)]
  have he := mul_le_mul_of_nonneg_left hsm (sqrt_nonneg (g:ℝ))
  have hh : √g * √m ≤ 2000 * (g:ℝ) + √g * √q := by linarith
  linarith [mul_le_mul_of_nonneg_left hh c_pos.le, mul_le_mul_of_nonneg_right Explicit.constants.2 (Nat.cast_nonneg (α:=ℝ) g)]

private theorem scale_identity (hg : 0<g) (hm : g≤m) :
    Polar.scale g m * (q:ℝ)^(((g:ℝ)+3)/4) =
    lead g * ((q:ℝ)/T g m)^B g * exp (X g m) := by
  have hp : (0:ℝ)<g := by exact_mod_cast hg
  have mg : (g:ℝ)≤m := by exact_mod_cast hm
  have ht : 0<T g m := by unfold T; linarith
  have hpow : √(2*π*X g m) = √(2*π*Elementary.H g) * T g m ^ (1/4:ℝ) := by
    rw [show X g m = Elementary.H g * √(T g m) by
          unfold X Elementary.H; rw [sqrt_mul hp.le]; ring,← mul_assoc,
          sqrt_mul (show 0≤2*π*Elementary.H g by unfold Elementary.H; positivity)]
    congr 1
    rw [sqrt_eq_rpow,sqrt_eq_rpow,← rpow_mul ht.le]
    norm_num
  have ha : B g = A g+1/4 := by unfold B A colorOrder; ring
  have h2 : T g m^B g = T g m^A g*T g m^(1/4:ℝ) := by
    rw [ha,rpow_add ht]
  rw [Polar.scale,hpow,div_rpow hp.le ht.le,div_rpow (Nat.cast_nonneg q) ht.le,h2,lead,
      show ((g:ℝ)+3)/4 = B g by unfold B colorOrder; ring]
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring


private theorem lead_upper (hg : 0<g) (hi : g≤41600000) :
    lead g ≤ exp (100 * (g:ℝ)) := by
  have h1 : (1:ℝ) ≤ g := by exact_mod_cast hg
  have hp : (0:ℝ) < g := by linarith
  have hi' : (g:ℝ) ≤ 41600000 := by exact_mod_cast hi
  have hs : 1 ≤ √g := by simpa using sqrt_le_sqrt h1
  have hh : (1:ℝ)/3 ≤ Elementary.H g := by
    unfold Elementary.H
    linarith [mul_le_mul_of_nonneg_left hs pi_pos.le,two_le_pi]
  have hd : 1 ≤ √(2*π*Elementary.H g) := by
    have he : 1 ≤ 2*π*Elementary.H g := by
      linarith [mul_le_mul_of_nonneg_left hh pi_pos.le,two_le_pi]
    simpa using sqrt_le_sqrt he
  have ha : A g ≤ g := by unfold A; linarith
  have ht : log (g:ℝ) ≤ 30 := by
    rw [log_le_iff_le_exp hp]
    have h2 := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤2)
      (show (2:ℝ)≤exp 1 by linarith [add_one_le_exp (1:ℝ)]) 30
    rw [←exp_nat_mul] at h2
    norm_num at h2
    linarith
  have he : (g:ℝ)^A g ≤ exp (30*g) := by
    rw [rpow_def_of_pos hp,exp_le_exp]
    exact mul_le_mul ht ha (show 0≤A g by unfold A; positivity) (by norm_num)
  unfold lead
  apply (div_le_self (by positivity) hd).trans
  calc
    _ ≤ exp 10 * exp (30*g) := mul_le_mul
      (by linarith [pi_le_four,add_one_le_exp 10]) he (by positivity) (by positivity)
    _ ≤ _ := by rw [← exp_add,exp_le_exp]; linarith

theorem scale_upper (hb : 10^210 ≤ q) (eq : n=g*q) (hg : 0<g) (hi : g≤41600000) (hm : q≤m)
    (hs : (m:ℝ)≤q+2000*√q) :
    Polar.scale g m ≤ exp (8100 * (g:ℝ)) * Z n / (q:ℝ)^(((g:ℝ)+3)/4) := by
  have hgq := (show g ≤ q by omega)
  have hgm := hgq.trans hm
  have gp : (0:ℝ)<g := by exact_mod_cast hg
  have hq : (0:ℝ)<q := by exact_mod_cast hg.trans_le hgq
  have h1 : (1:ℝ) ≤ g := by exact_mod_cast hg
  have ht : (q:ℝ) ≤ T g m := by
    unfold T
    linarith [show (g:ℝ)≤q by exact_mod_cast hgq,show (q:ℝ)≤m by exact_mod_cast hm]
  have ht' := hq.trans_le ht
  have rb : ((q:ℝ)/T g m)^B g ≤ 1 :=
    rpow_le_one (by positivity) ((div_le_one ht').mpr ht) (by unfold B colorOrder; linarith)
  have lp : 0≤lead g := by unfold lead Elementary.H; positivity
  rw [le_div_iff₀ (by positivity),scale_identity hg hgm]
  have hl := (mul_le_of_le_one_right lp rb).trans (lead_upper hg hi)
  calc
    _ ≤ exp (100 * (g:ℝ)) * exp (8000 * (g:ℝ) + c*√n) :=
      mul_le_mul hl (exp_le_exp.mpr (x_upper hb eq hg hi hm hs)) (by positivity) (by positivity)
    _ ≤ _ := by unfold Z; rw [← exp_add,← exp_add,exp_le_exp]; linarith

theorem scale_lower (hn : 1 ≤ n) : Z n ≤ 50 * (n:ℝ) * Polar.scale 1 n := by
  have h1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  have ht : 0 < T 1 n := by unfold T; norm_num; linarith
  have hr : 1/24 ≤ (n:ℝ) / T 1 n := by
    rw [le_div_iff₀ ht]; unfold T; norm_num; linarith
  have he := (exp_window (g:=1) (by decide) hn).2
  rw [Nat.cast_one,one_mul] at he
  have hz : Z n ≤ 3 * exp (X 1 n) := by
    unfold Z
    calc
      _ ≤ exp (1 + X 1 n) := exp_le_exp.mpr (by linarith [pi_le_four])
      _ ≤ _ := by rw [exp_add]; gcongr; linarith [exp_one_lt_d9]
  have hk : 3 ≤ 50 * Leading.amplitude 1 := by
    rw [Leading.amplitude_one,Leading.K,← mul_div_assoc,le_div_iff₀ (by positivity)]
    have : √3 ≤ 2 := sqrt_le_iff.mpr ⟨by norm_num,by norm_num⟩
    linarith
  have ha : 3 ≤ 50 * (lead 1 * ((n:ℝ)/T 1 n)^B 1) := by
    apply hk.trans
    unfold Leading.amplitude
    have hlead : 0 ≤ lead 1 := by unfold lead Elementary.H; positivity
    have hb : 0≤B 1 := by norm_num [B,colorOrder]
    gcongr
  have hv := scale_identity (q:=n) (g:=1) (by decide) hn
  rw [show (((1:ℕ):ℝ)+3)/4 = 1 by norm_num,rpow_one] at hv
  apply hz.trans
  rw [show 50 * (n:ℝ) * Polar.scale 1 n = 50 * (Polar.scale 1 n * n) by ring,hv,← mul_assoc]
  exact mul_le_mul_of_nonneg_right ha (by positivity)

theorem lower_at (hb : 10^210 ≤ n) : Explicit.Lower n := by
  have hn : 1 ≤ n := by omega
  have hx := x_lower (n:=n) (g:=1) hb (one_mul n).symm (by decide) (by decide) (m:=n) le_rfl
  exact Explicit.lower_of_scale Explicit.arcEstimate hn ((sqrt_big hb).trans hx) (scale_lower hn)

theorem partition_lower (h : (1000000:ℝ) ≤ log n) : Explicit.Lower n :=
  lower_at (log_q (by linarith))

theorem uniform (hq : 10^210 ≤ q) (eq : n=g*q) (hg : 0<g) (hi : g≤41600000)
    (hm : q≤m) (hs : (m:ℝ)≤q+2000*√q) :
    partitionPart g m ≤ exp (10000*(g:ℝ)) * Z n / (q:ℝ)^(((g:ℝ)+3)/4) := by
  have hgm : g≤m := by omega
  have hx : (10:ℝ)^100 ≤ X g m := (sqrt_big hq).trans
    ((sqrt_le_sqrt (by exact_mod_cast (show q≤n by rw [eq]; exact Nat.le_mul_of_pos_left _ hg))).trans
    (x_lower hq eq hg hi hm))
  have h1g : (1:ℝ) ≤ g := by exact_mod_cast hg
  have h3 : 3 * exp (8100*(g:ℝ)) ≤ exp (10000*(g:ℝ)) := by
    rw [←le_div_iff₀ (exp_pos _),←exp_sub]
    linarith [add_one_le_exp (10000*(g:ℝ)-8100*g)]
  have hsp := scale_upper hq eq hg hi hm hs
  have hp := AllColors.scale_pos hg hgm
  have he := Circle.quant_estimate hg hi hx
  have h1 : 1 ≤ X g m := by linarith
  have hu := CircleArc.quant_upper g (x:=X g m) (by linarith)
  have h2 := div_le_self (by norm_num : (0:ℝ)≤1) (one_le_pow₀ h1 (n:=10))
  have hh : partitionPart g m / Polar.scale g m ≤ 3 := by linarith [(abs_le.mp he).2]
  apply ((div_le_iff₀ hp).mp hh).trans
  apply (mul_le_mul_of_nonneg_left hsp (by norm_num : (0:ℝ)≤3)).trans
  rw [←mul_div_assoc,←mul_assoc]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right h3 (zpos _).le) (by positivity)

private theorem combine_powers (hg : 0<g) (hi : g≤9) {x : ℝ} (hq : (1:ℝ) ≤ q)
    (hx : √q ≤ x) :
    (q:ℝ)^(13/4:ℝ) ≤ (q:ℝ)^(((g:ℝ)+3)/4) * x^(degree g+1) := by
  have qp : 0 < (q:ℝ) := by linarith
  apply le_trans _ (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (sqrt_nonneg _) hx (degree g+1))
    (rpow_nonneg (Nat.cast_nonneg q) (((g:ℝ)+3)/4)))
  rw [sqrt_eq_rpow,← rpow_mul_natCast qp.le, ← rpow_add qp]
  apply rpow_le_rpow_of_exponent_le hq
  have h : 10 ≤ g+2*(degree g+1) := by unfold degree; omega
  have h' : (10:ℝ) ≤ g+2*((degree g:ℝ)+1) := by exact_mod_cast h
  push_cast
  linarith

theorem short_error (hb : 10^210 ≤ q) (eq : n=g*q) (hg : 0<g) (hi : g≤9)
    (hm : q≤m) (hs : (m:ℝ)≤q+2000*√q) :
    |partitionPart g m - elementaryPart g m| ≤ exp 100000 * Z n / (q:ℝ)^(13/4:ℝ) := by
  have big : g≤41600000 := by omega
  have gp : g ≤ q := by omega
  have hq : (1:ℝ) ≤ q := by exact_mod_cast hg.trans_le gp
  have qp : 0 < (q:ℝ) := by linarith
  have h9 : (g:ℝ)≤9 := by exact_mod_cast hi
  have ample : (10:ℝ)^23 * exp (8100*(g:ℝ)) ≤ exp 100000 := by
    rw [←le_div_iff₀ (exp_pos _),←exp_sub,←log_le_iff_le_exp (by positivity),log_pow]
    push_cast
    linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<10)]
  have hx := x_lower hb eq hg big hm
  have hx' : √q ≤ X g m :=
    (sqrt_le_sqrt (Nat.cast_le.mpr (show q≤n by rw [eq]; exact Nat.le_mul_of_pos_left _ hg))).trans hx
  have xp : 0 < X g m := (sqrt_pos.mpr qp).trans_le hx'
  have sp := AllColors.scale_pos hg (gp.trans hm)
  have hz := zpos n
  have he := Explicit.normalized_bound Explicit.arcEstimate hg hi ((sqrt_big hb).trans hx')
  have hu := mul_le_mul he (scale_upper hb eq hg big hm hs) sp.le (by positivity)
  rw [← abs_of_pos sp,← abs_mul, abs_of_pos sp, sub_mul,div_mul_cancel₀ _ sp.ne', mul_comm (Watson.series ..)] at hu
  rw [Polar.elementary_eq,← Watson.nine (show g ∈ rows from Finset.mem_Icc.mpr ⟨hg,hi⟩) _ xp]
  refine hu.trans ?_
  rw [div_mul_div_comm,← mul_assoc,mul_comm (X g m ^ _)]
  exact div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_right ample hz.le)
    (by positivity) (combine_powers hg hi hq hx')
end
end A002956.Low
