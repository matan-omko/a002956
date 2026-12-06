import A002956.AllColors
import A002956.Leading

namespace A002956.SharpTwo
open Filter Topology Elementary Descent Real Finset
noncomputable section

/-- The first omitted coefficient in the two-color row, including the
normalization from the saddle variable X back to the integer m. -/
def L := Leading.amplitude 2 * (3/(4*π^2))^2 * (10395/32768)

theorem L_pos : 0 < L := by unfold L Leading.amplitude lead H; positivity

def weight (m : ℕ) := (m:ℝ)^2 * ((m:ℝ)^(1/4:ℝ)*m / Z (2*m))

theorem stretch (s : ℕ) :
    Tendsto (fun m : ℕ => (m:ℝ)^2 / X 2 (m+s)^4) atTop (𝓝 ((3/(4*π^2))^2)) := by
  have h : Tendsto (fun m : ℕ => X 2 (m+s)^2 / m) atTop (𝓝 (4*π^2/3)) := by
    have ht := (tendsto_natCast_atTop_atTop (R:=ℝ)).const_div_atTop
      (π^2/36*2*(24*(s:ℝ)-2))
    have h0 := ht.const_add (4*π^2/3)
    rw [add_zero] at h0
    apply h0.congr'
    filter_upwards [eventually_ge_atTop (2:ℕ)] with m hm
    have hp : (2:ℝ)≤m := by exact_mod_cast hm
    have hp' : (0:ℝ)<m := by linarith
    have hx : 0 < T 2 (m+s) := by
      unfold T
      push_cast
      linarith [Nat.cast_nonneg (α:=ℝ) s]
    rw [X,div_pow,mul_pow,Real.sq_sqrt (by positivity)]
    field_simp
    unfold T
    push_cast
    ring
  have hi := (h.inv₀ (by positivity)).pow 2
  rw [inv_div] at hi
  apply hi.congr'
  filter_upwards with m
  simp only [inv_div,div_pow,←pow_mul]

theorem scaled (s : ℕ) :
    Tendsto (fun m : ℕ => ((m:ℝ)^(1/4:ℝ)*m / Z (2*m)) * Polar.scale 2 (m+s))
      atTop (𝓝 (Leading.amplitude 2)) := by
  have he := Leading.shift_limit (by decide : 0<2) s
  have hc : colorOrder 2=1/4 := by norm_num [colorOrder]
  rw [hc] at he
  have hs := (series_limit 2).comp ((X_limit (by decide : 0<2)).comp (tendsto_add_atTop_nat s))
  have h := he.div hs one_ne_zero
  rw [div_one] at h
  apply h.congr'
  filter_upwards [hs.eventually_ne one_ne_zero] with m hm
  simp only [Function.comp_apply,Pi.div_apply] at hm ⊢
  rw [Polar.elementary_eq,←mul_assoc,mul_div_cancel_right₀ _ hm]

theorem shift_of_coeff
    (hc : Watson.coefficient 2 4 = 10395/32768)
    (hs : ∀ x : ℝ, 0<x → Watson.series 2 3 x = series 2 x)
    (s : ℕ) :
    Tendsto (fun m => weight m * (partitionPart 2 (m+s)-elementaryPart 2 (m+s)))
      atTop (𝓝 L) := by
  have hn := (AllColors.next_term_limit (by decide : 0<2) 3).comp (tendsto_add_atTop_nat s)
  rw [show 3+1=(4:ℕ) by decide,hc] at hn
  have hh := ((scaled s).mul (stretch s)).mul hn
  apply hh.congr'
  filter_upwards [eventually_ge_atTop (2:ℕ),
    ((X_limit (by decide : 0<2)).comp (tendsto_add_atTop_nat s)).eventually
      (eventually_gt_atTop (0:ℝ))] with m hm hx
  have hp := AllColors.scale_pos (by decide : 0<2) (show 2≤m+s by omega)
  simp only [Function.comp_apply] at hx ⊢
  rw [hs _ hx,Polar.elementary_eq,weight]
  have hz := zpos (2*m)
  field_simp [hp.ne',hx.ne',hz.ne']
  ring

theorem difference (he : ∀ s : ℕ, Tendsto (fun m => weight m *
    (partitionPart 2 (m+s)-elementaryPart 2 (m+s))) atTop (𝓝 L)) (j s : ℕ) :
    Tendsto (fun m => weight m * (delta (partitionPart 2) j (m+s) -
      delta (elementaryPart 2) j (m+s))) atTop (𝓝 (if j=0 then L else 0)) := by
  induction j generalizing s with
  | zero => exact he s
  | succ j ih =>
    have h := (ih (s+1)).sub (ih s)
    rw [sub_self] at h
    rw [if_neg (Nat.succ_ne_zero _)]
    apply h.congr'
    filter_upwards with m
    simp only [delta,Nat.add_assoc]
    ring

theorem combine (he : ∀ s : ℕ, Tendsto (fun m => weight m *
    (partitionPart 2 (m+s)-elementaryPart 2 (m+s))) atTop (𝓝 L)) :
    Tendsto (fun m => weight m *
      ((∑ j ∈ range (degree 2+1), Leading.coeff 2 j * delta (partitionPart 2) j m) -
        Leading.value 2 m)) atTop (𝓝 L) := by
  have h := tendsto_finset_sum (range (degree 2+1))
    (fun j _ => (difference he j 0).const_mul (Leading.coeff 2 j))
  have hc : Leading.coeff 2 0=1 := by norm_num [Leading.coeff,moments]
  simp only [Nat.add_zero,mul_ite,mul_zero,sum_ite_eq',mem_range,Nat.zero_lt_succ,
    if_true,hc,one_mul] at h
  apply h.congr'
  filter_upwards with m
  rw [Leading.value,←sum_sub_distrib,mul_sum]
  exact sum_congr rfl (fun _ _ => by ring)

end
end A002956.SharpTwo
