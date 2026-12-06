import A002956.MassScale

namespace A002956.Leading
open Filter Topology Finset Elementary Descent LiftedParts
noncomputable section

def K : ℝ := 1 / (4*Real.sqrt 3)
def amplitude (g : ℕ) := lead g * (1/24:ℝ)^B g

theorem amplitude_one : amplitude 1 = K := by
  have he : Real.sqrt (2*Real.pi*(Real.pi/6)) = Real.pi/Real.sqrt 3 := by
    rw [show 2*Real.pi*(Real.pi/6) = Real.pi^2/3 by ring, Real.sqrt_div (by positivity),
      Real.sqrt_sq Real.pi_pos.le]
  norm_num [amplitude,lead,A,H,B,colorOrder,K,he]
  field_simp
  linear_combination 8 * Real.pi * Real.sq_sqrt (by norm_num : (0:ℝ)≤3)

theorem root_gap {g : ℕ} (hg : 0<g) (s : ℕ) :
    Tendsto (fun m : ℕ => X g (m+s) - c*Real.sqrt (↑(g*m))) atTop (𝓝 0) := by
  have ht : Tendsto (fun m : ℕ => X g (m+s) + c*Real.sqrt (↑(g*m))) atTop atTop := by
    apply tendsto_atTop_mono' atTop _ ((X_limit hg).comp (tendsto_add_atTop_nat s))
    filter_upwards with m
    exact le_add_of_nonneg_right (mul_nonneg c_pos.le (Real.sqrt_nonneg _))
  apply (ht.const_div_atTop (Real.pi^2/36*g*(24*(s:ℝ)-g))).congr'
  filter_upwards [eventually_ge_atTop g,ht.eventually (eventually_gt_atTop 0)] with m hm hp
  rw [div_eq_iff hp.ne', mul_comm (_ - _) _, ← sq_sub_sq]
  have hT : 0 < T g (m+s) := by
    unfold T
    have h : (g:ℝ) ≤ ↑(m+s) := by exact_mod_cast (show g≤m+s by omega)
    linarith [show (0:ℝ)<g by exact_mod_cast hg]
  rw [X,div_pow,mul_pow,Real.sq_sqrt (by positivity),mul_pow,
    Real.sq_sqrt (by positivity),c,div_pow,mul_pow,Real.sq_sqrt (by norm_num),T]
  push_cast
  ring

theorem shift_limit {g : ℕ} (hg : 0<g) (s : ℕ) :
    Tendsto (fun m : ℕ => ((m:ℝ)^colorOrder g*m / Z (g*m)) * elementaryPart g (m+s))
      atTop (𝓝 (amplitude g)) := by
  have hcast := (tendsto_natCast_atTop_atTop (R:=ℝ)).comp (tendsto_add_atTop_nat s)
  have ht : Tendsto (fun m : ℕ => T g (m+s)) atTop atTop := by
    apply tendsto_atTop_mono' atTop _ hcast
    filter_upwards [eventually_ge_atTop g] with m hm
    change ((m+s:ℕ):ℝ) ≤ 24*↑(m+s) - g
    linarith [show (g:ℝ) ≤ ↑(m+s) by exact_mod_cast (show g≤m+s by omega)]
  have hfrac : Tendsto (fun m : ℕ => ((m+s:ℕ):ℝ) / T g (m+s)) atTop (𝓝 (1/24)) := by
    have hh := (tendsto_const_nhds (x:=(1/24:ℝ))).add (ht.const_div_atTop ((g:ℝ)/24))
    rw [add_zero] at hh
    apply hh.congr'
    filter_upwards [ht.eventually (eventually_gt_atTop 0)] with m hm
    field_simp only [hm.ne',show (24:ℝ) ≠ 0 by norm_num]
    unfold T
    ring
  have hratio : Tendsto (fun m : ℕ => (m:ℝ) / ↑(m+s)) atTop (𝓝 1) := by
    have hh := (tendsto_const_nhds (x:=(1:ℝ))).sub (hcast.const_div_atTop (s:ℝ))
    rw [sub_zero] at hh
    apply hh.congr'
    filter_upwards [eventually_ge_atTop g] with m hm
    have hp : (0:ℝ)<↑(m+s) := by exact_mod_cast (show 0<m+s by omega)
    simp only [Function.comp_apply]
    rw [eq_div_iff hp.ne',sub_mul,div_mul_cancel₀ _ hp.ne',Nat.cast_add]; ring
  have h := (((((hfrac.rpow_const (p:=B g) (Or.inl (by norm_num))).const_mul (lead g)).mul
    ((series_limit g).comp ((X_limit hg).comp (tendsto_add_atTop_nat s)))).mul
    (root_gap hg s).rexp).mul (hratio.rpow_const (p:=colorOrder g) (Or.inl one_ne_zero))).mul hratio
  simp only [Real.exp_zero,Real.one_rpow,mul_one] at h
  apply h.congr'
  filter_upwards [eventually_ge_atTop g] with m hm
  have hmp : (0:ℝ)<↑(m+s) := by exact_mod_cast (show 0<m+s by omega)
  simp only [Function.comp_apply,Real.exp_sub,Real.div_rpow (Nat.cast_nonneg m) hmp.le,Z]
  have he := normal hg (show g≤m+s by omega)
  have hne := (Real.rpow_pos_of_pos hmp (colorOrder g)).ne'
  field_simp only [hne,hmp.ne',(Real.exp_pos _).ne']
  linear_combination -(m:ℝ)^colorOrder g * m * Real.exp (c * Real.sqrt ↑(g*m)) * he


def coeff (g j : ℕ) : ℝ := (((moments g)[j]?.getD 0 : ℚ) : ℝ)
def value (g m : ℕ) := ∑ j ∈ range (degree g+1), coeff g j * delta (elementaryPart g) j m

theorem difference_limit {g : ℕ} (hg : 0<g) (j s : ℕ) :
    Tendsto (fun m : ℕ => ((m:ℝ)^colorOrder g*m / Z (g*m)) * delta (elementaryPart g) j (m+s))
      atTop (𝓝 (if j = 0 then amplitude g else 0)) := by
  induction j generalizing s with
  | zero => simpa [delta] using shift_limit hg s
  | succ j ih =>
    simpa only [delta,Nat.add_assoc,mul_sub,sub_self,if_neg (Nat.succ_ne_zero j)] using
      (ih (s+1)).sub (ih s)

theorem value_limit {g : ℕ} (hg : 0<g) :
    Tendsto (fun m : ℕ => ((m:ℝ)^colorOrder g*m / Z (g*m)) * value g m)
      atTop (𝓝 (coeff g 0 * amplitude g)) := by
  have h := tendsto_finset_sum (range (degree g+1)) (fun j _ =>
    (difference_limit hg j 0).const_mul (coeff g j))
  simp only [Nat.add_zero,mul_ite,mul_zero,sum_ite_eq',mem_range,Nat.zero_lt_succ,if_true] at h
  apply h.congr'
  filter_upwards with m
  rw [value, mul_sum]
  exact sum_congr rfl (fun _ _ => by ring)

theorem small {g : ℕ} (hg : 1<g) :
    Tendsto (fun m : ℕ => ((m:ℝ) / Z (g*m)) * value g m) atTop (𝓝 0) := by
  have hco : 0<colorOrder g := by
    unfold colorOrder
    have : (1:ℝ)<g := by exact_mod_cast hg
    linarith
  have h := (value_limit (show 0<g by omega)).div_atTop
    ((tendsto_rpow_atTop hco).comp (tendsto_natCast_atTop_atTop (R:=ℝ)))
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0:ℕ)] with m hm
  simp only [Function.comp_apply]
  have he := (Real.rpow_pos_of_pos (show (0:ℝ)<m by exact_mod_cast hm) (colorOrder g)).ne'
  rw [div_eq_iff he]; ring

def unitScale (n : ℕ) : ℝ := (n:ℝ)/((n.totient:ℝ)*Z n)

theorem row_limit {g : ℕ} (hg : 0<g) :
    Tendsto (fun n => unitScale n * formulaRow elementaryPart g n) atTop
      (𝓝 (if g=1 then K else 0)) := by
  by_cases h : g=1
  · subst g
    have hh := value_limit (show 0<1 by decide)
    have h0 : coeff 1 0 = 1 := by norm_num [coeff,moments]
    simp only [h0,amplitude_one,one_mul,colorOrder,Nat.cast_one,sub_self,zero_div,
      Real.rpow_zero,if_true] at hh ⊢
    apply hh.congr'
    filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    have ht : (0:ℝ)<n.totient := by exact_mod_cast Nat.totient_pos.mpr hn
    simp only [formulaRow,if_pos (one_dvd _),Nat.div_one,unitScale,value,coeff]
    rw [← mul_assoc,show (n:ℝ)/(↑n.totient * Z n) * ↑n.totient = n/Z n by
      rw [mul_comm (↑n.totient : ℝ) (Z n), ← div_div,div_mul_cancel₀ _ ht.ne']]
  rw [if_neg h, tendsto_zero_iff_abs_tendsto_zero]
  have hd : Tendsto (fun n : ℕ => n/g) atTop atTop := by
    apply tendsto_atTop.2
    intro b
    filter_upwards [eventually_ge_atTop (b*g)] with n hn
    exact (Nat.le_div_iff_mul_le hg).mpr hn
  have hb := ((small (show 1<g by omega)).comp hd).abs.const_mul (g:ℝ)
  rw [abs_zero,mul_zero] at hb
  apply squeeze_zero' _ _ hb
  · exact Eventually.of_forall (fun _ => abs_nonneg _)
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  by_cases dvd : g∣n
  · obtain ⟨q,rfl⟩ := dvd
    have ht : (0:ℝ)<(g*q).totient := by exact_mod_cast Nat.totient_pos.mpr hn
    have tm : (q.totient:ℝ)≤(g*q).totient := by
      exact_mod_cast Nat.le_of_dvd (Nat.totient_pos.mpr hn) (Nat.totient_dvd_of_dvd (dvd_mul_left q g))
    simp only [Function.comp_apply,formulaRow,if_pos (dvd_mul_right g q),Nat.mul_div_cancel_left _ hg]
    change |unitScale (g*q) * (↑q.totient * value g q)| ≤ _
    rw [show unitScale (g*q) * (↑q.totient * value g q) =
        ((q.totient:ℝ)/(g*q).totient) * (g * ((q / Z (g*q)) * value g q)) by
          unfold unitScale; rw [Nat.cast_mul]; ring,abs_mul,abs_of_nonneg (by positivity :
            (0:ℝ)≤(q.totient:ℝ)/(g*q).totient),abs_mul,Nat.abs_cast]
    exact mul_le_of_le_one_left (by positivity) ((div_le_one ht).mpr tm)
  · simp only [Function.comp_apply,formulaRow,if_neg dvd,mul_zero,abs_zero]
    positivity

theorem scaled_F : Tendsto (fun n => unitScale n * F n) atTop (𝓝 K) := by
  have h := tendsto_finset_sum rows (fun g hg => row_limit (show 0<g from (mem_Icc.mp hg).1))
  simpa only [F,total,mul_sum,sum_ite_eq',if_pos (show 1∈rows by decide)] using h

def main (n : ℕ) := (n.totient:ℝ) * Real.exp (Real.pi*Real.sqrt (2*(n:ℝ)/3)) /
  (4 * Real.sqrt 3 * n)

theorem ratio (f : ℕ → ℝ) (n : ℕ) : f n / main n = unitScale n * f n / K := by
  have h : Real.pi*Real.sqrt (2*(n:ℝ)/3) = c*Real.sqrt n := by
    rw [show 2*(n:ℝ)/3 = 24*(n:ℝ)/6^2 by ring,Real.sqrt_div (by positivity),
      Real.sqrt_sq (by norm_num),Real.sqrt_mul (by norm_num)]
    unfold c
    ring
  rw [main,h,unitScale,Z,K]
  simp only [div_eq_mul_inv,mul_inv_rev,inv_inv,inv_one]
  ring

theorem F_asymptotic : Tendsto (fun n => F n / main n) atTop (𝓝 1) := by
  have hk : K≠0 := by unfold K; positivity
  simpa only [ratio,div_self hk] using scaled_F.div_const K

theorem relative_limit {f : ℕ → ℝ} (h : Target f) :
    Tendsto (fun n => f n / actual n) atTop (𝓝 1) := by
  obtain ⟨N,hN⟩ := h
  have hz := ((tendsto_pow_atTop (by decide : (2:ℕ)≠0)).comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))).const_div_atTop 1
  rw [tendsto_iff_norm_sub_tendsto_zero]
  apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) _ hz
  filter_upwards [eventually_ge_atTop N,eventually_gt_atTop (0:ℕ)] with n hn hp
  have ha : 0<actual n := by unfold actual; exact_mod_cast a_pos hp
  rw [Real.norm_eq_abs,div_sub_one ha.ne',abs_div,abs_of_pos ha,abs_sub_comm]
  exact (hN n hn).le

theorem actual_of_target (h : Target F) :
    Tendsto (fun n => actual n / main n) atTop (𝓝 1) := by
  have hF := relative_limit h
  have hr := F_asymptotic.div hF one_ne_zero
  rw [div_one] at hr
  apply hr.congr'
  filter_upwards [hF.eventually_ne one_ne_zero] with n hn
  have hf : F n ≠ 0 := fun he => hn (by rw [he,zero_div])
  change F n / main n / (F n / actual n) = _
  rw [div_div_div_comm,div_self hf,one_div,inv_div]

end
end A002956.Leading
