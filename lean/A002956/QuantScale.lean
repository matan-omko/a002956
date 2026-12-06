import A002956.ExplicitThreshold
import A002956.PartitionScale

namespace A002956.Explicit
open Elementary Real Descent
noncomputable section
variable {n g q m : ℕ}

theorem sqrt_huge (h : Range n) : (10:ℝ)^100 ≤ √n := by
  rw [sqrt_eq_rpow, rpow_def_of_pos h.huge.large.pos, ← log_le_iff_le_exp (by positivity),
      log_pow]
  unfold Range at h
  push_cast
  linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<10)]

theorem large_q (h : Range n) (eq : n=g*q) (hi : g≤41600000) : g ≤ q := by
  have hn : (10:ℝ)^20 ≤ n := by
    simpa only [rpow_one] using power h.huge.large (a:=1) (C:=10^20) (by norm_num) le_rfl
  have hn' : 10^20 ≤ n := by exact_mod_cast hn
  by_contra! hq
  have := Nat.mul_le_mul hi (hq.le.trans hi)
  omega

theorem x_lower (h : Range n) (eq : n=g*q) (hg : 0<g) (hi : g≤41600000) (hm : q≤m) :
    √n ≤ X g m := by
  have hgm : (g:ℝ) ≤ m := by exact_mod_cast (large_q h eq hi).trans hm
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

theorem x_upper (h : Range n) (eq : n=g*q) (hg : 0<g) (hi : g≤41600000) (hm : q≤m)
    (hs : (m:ℝ)≤q+10^17*√q) : X g m ≤ 10^23 + c*√n := by
  have hg' : (g:ℝ) ≤ 41600000 := by exact_mod_cast hi
  have hsg : √g ≤ (10:ℝ)^4 := sqrt_le_iff.mpr ⟨by positivity,by linarith⟩
  have hsm : √m ≤ √q + 10^17 := by
    apply sqrt_le_iff.mpr
    refine ⟨by positivity,?_⟩
    nlinarith [sq_sqrt (Nat.cast_nonneg (α:=ℝ) q),sqrt_nonneg (q:ℝ)]
  apply (exp_window hg ((large_q h eq hi).trans hm)).1.trans
  rw [eq,Nat.cast_mul,sqrt_mul (Nat.cast_nonneg g),sqrt_mul (Nat.cast_nonneg g)]
  have he := mul_le_mul_of_nonneg_left hsm (sqrt_nonneg (g:ℝ))
  have hh : √g * √m ≤ 10^21 + √g * √q := by linarith
  linarith [mul_le_mul_of_nonneg_left hh c_pos.le,constants.2]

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
    lead g ≤ exp (10^21) := by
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
  have ha : A g ≤ 10^8 := by unfold A; linarith
  have ht : log (g:ℝ) ≤ 10^8 := by linarith [log_le_sub_one_of_pos hp]
  have he : (g:ℝ)^A g ≤ exp (10^16) := by
    rw [rpow_def_of_pos hp,exp_le_exp]
    have hb := mul_le_mul ht ha (show 0≤A g by unfold A; positivity) (by norm_num)
    linarith
  unfold lead
  apply (div_le_self (by positivity) hd).trans
  calc
    _ ≤ exp 10 * exp (10^16) := mul_le_mul
      (by linarith [pi_le_four,add_one_le_exp 10]) he (by positivity) (by positivity)
    _ ≤ _ := by rw [← exp_add,exp_le_exp]; norm_num

theorem scale_upper (h : Range n) (eq : n=g*q) (hg : 0<g) (hi : g≤41600000) (hm : q≤m)
    (hs : (m:ℝ)≤q+10^17*√q) :
    Polar.scale g m ≤ exp (10^24) * Z n / (q:ℝ)^(((g:ℝ)+3)/4) := by
  have hgq := large_q h eq hi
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
    _ ≤ exp (10^21) * exp (10^23 + c*√n) :=
      mul_le_mul hl (exp_le_exp.mpr (x_upper h eq hg hi hm hs)) (by positivity) (by positivity)
    _ ≤ _ := by unfold Z; rw [← exp_add,← exp_add,exp_le_exp]; linarith

theorem scale_lower (h : Range n) : Z n ≤ 50 * (n:ℝ) * Polar.scale 1 n := by
  have hp := h.huge.large.pos
  have hn : 1 ≤ n := by have := h.huge.large.two; omega
  have ht : 0 < T 1 n := by unfold T; norm_num; linarith [h.huge.large.one]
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

end
end A002956.Explicit
