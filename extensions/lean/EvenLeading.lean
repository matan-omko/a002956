import EvenProfile
import A002956.SignedMain

/-! # First omitted profile for every positive spacing

We compare to the unit-step formulas. Their first omitted coefficient
changes by precisely the first omitted jet difference. The elementary
replacement contributes the same Watson correction, since the change
of stencil has zero constant term. -/

namespace A002956.EvenStep
open Polynomial Finset Filter Asymptotics Topology Power
noncomputable section

variable {g K d : ℕ}

private theorem scaled_gap (h : ℕ) (a b : ℕ → ℚ) (d : ℕ) (hd : ∀ i < d, a i = b i) :
    scaled h a d - scaled h b d = (d.factorial:ℚ) * (a d-b d) := by
  have aux (j i : ℕ) (hi : i+j ≤ d) :
      jet h a j i - jet h b j i =
      ((i+j).factorial:ℚ) * (a (i+j)-b (i+j)) := by
    induction j generalizing i with
    | zero => simp [jet,mul_sub]
    | succ j ih =>
      have he := ih i (by omega)
      rw [hd _ (by omega),sub_self,mul_zero,sub_eq_zero] at he
      rw [jet,jet,he,add_sub_add_right_eq_sub,ih _ (by omega),
        show i+1+j=i+(j+1) by omega]
  simpa [scaled] using aux d 0 (by omega)

def changePoly (h : ℕ) (c : ℕ → ℚ) (d : ℕ) := trunc c d - stencil h c d

theorem change_top {h : ℕ} (hh : 0 < h) (c : ℕ → ℚ) (d : ℕ) :
    (changePoly h c d).coeff (d+1) = coeff h c (d+1) - c (d+1) := by
  have he : ∀ i ≤ d, c i = (stencil h c d).coeff i := by
    intro i hi
    have hx := X_pow_dvd_iff.mp (transfer hh c d) i (by omega)
    rw [coeff_sub,sub_eq_zero] at hx
    rw [← show (trunc c d).coeff i = c i by
          simp [trunc,finset_sum_coeff,coeff_C_mul_X_pow,show i < d+1 by omega]]
    exact hx
  have hz (a : ℕ → ℚ) : (trunc a d).coeff (d+1) = 0 := by
    simp [trunc,finset_sum_coeff,coeff_C_mul_X_pow]
  have ht := scaled_gap h c (stencil h c d).coeff (d+1) (fun i hi => he i (by omega))
  have hg : scaled h (stencil h c d).coeff (d+1) = 0 := by
    rw [stencil,scaled_comp hh,hz,mul_zero]
  rw [hg,sub_zero] at ht
  rw [changePoly,coeff_sub,hz,coeff,ht,mul_div_cancel_left₀ _ (by positivity)]
  ring

private theorem source_fit (b : Bool) (hg : 0 < g) (K d : ℕ) (p : ℚ[X]) :
    ∃ a, Fit (fun q => prefactor g q * act p (source b K g) q) a d := by
  have hf (j : ℕ) : ∃ a, Fit (fun q => prefactor g q * delta (source b K g) j q) a d := by
    cases b
    · exact difference_fit hg d j 0
    · exact elementary_difference_fit hg (K+1) d j 0
  obtain ⟨a,ha⟩ := fit_linear_combination (p:=prefactor g) (f:=delta (source b K g))
    p.support (fun j => (p.coeff j:ℝ)) hf
  refine ⟨a,?_⟩
  have he (q : ℕ) : act p (source b K g) q =
      ∑ j ∈ p.support, (p.coeff j:ℝ) * delta (source b K g) j q := by
    conv_lhs => rw [p.as_sum_support_C_mul_X_pow]
    simp only [map_sum,LinearMap.sum_apply,sum_apply,act_monomial]
  simpa only [he] using ha

private theorem difference_switch (hg : 0 < g) (d i s : ℕ) :
    Tendsto (fun q : ℕ => prefactor g q *
      delta (fun m => partitionPart g m - Deep.basis g d m) (i+1) (q+s) /
        (1/Real.sqrt q)^(d+1)) atTop (𝓝 0) := by
  induction i generalizing s with
  | zero =>
    simpa only [delta,Nat.add_assoc,mul_sub,sub_div,sub_self] using
      (signed_watson hg d (s+1)).sub (signed_watson hg d s)
  | succ i ih =>
    simpa only [delta,Nat.add_assoc,mul_sub,sub_div,sub_self] using
      (ih (s+1)).sub (ih s)

private theorem source_limit (b : Bool) (hg : 0 < g) (hd : (K+1-g)/2 = d) (i : ℕ) :
    Tendsto (fun q : ℕ => prefactor g q * delta (source b K g) (d+1+i) q /
        (1/Real.sqrt q)^(d+1)) atTop
      (𝓝 (if i = 0 then Leading.amplitude g * (Deep.Unsum.speed g/2)^(d+1) else 0)) := by
  have hp : Tendsto (fun q : ℕ => prefactor g q * delta (partitionPart g) (d+1+i) q /
      (1/Real.sqrt q)^(d+1)) atTop
      (𝓝 (if i = 0 then Leading.amplitude g * (Deep.Unsum.speed g/2)^(d+1) else 0)) := by
    have hu := signed_difference hg (d+1+i)
    have ht := hu.mul (parameter_limit.pow i)
    rw [show Leading.amplitude g * (Deep.Unsum.speed g/2)^(d+1+i) * 0^i =
        (if i = 0 then Leading.amplitude g * (Deep.Unsum.speed g/2)^(d+1) else 0) by
          cases i <;> simp]
      at ht
    apply ht.congr'
    filter_upwards [eventually_gt_atTop (0:ℕ)] with q hq
    rw [←prefactor_div hq,pow_add]
    field_simp; ring
  cases b
  · exact hp
  · have hz := difference_switch hg d (d+i) 0
    have hs := hp.sub hz
    rw [sub_zero] at hs
    apply hs.congr'
    filter_upwards with q
    simp only [source,if_true,Deep.elementary,hd,delta_sub,Nat.add_zero,
      show d+i+1=d+1+i by omega]
    ring

private theorem poly_limit (b : Bool) (hg : 0 < g) (hd : (K+1-g)/2 = d)
    (p : ℚ[X]) (hp : X^(d+1) ∣ p) :
    Tendsto (fun q : ℕ => prefactor g q * act p (source b K g) q /
        (1/Real.sqrt q)^(d+1)) atTop
      (𝓝 ((p.coeff (d+1) : ℝ) * (Leading.amplitude g * (Deep.Unsum.speed g/2)^(d+1)))) := by
  obtain ⟨r,rfl⟩ := hp
  induction r using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [mul_add,coeff_add,Rat.cast_add,add_mul]
    apply (hp.add hq).congr'
    filter_upwards with q
    rw [map_add,LinearMap.add_apply,Pi.add_apply,mul_add,add_div]
  | monomial i a =>
    rw [←C_mul_X_pow_eq_monomial,mul_left_comm,←pow_add,coeff_C_mul_X_pow]
    have ht := (source_limit b hg hd i).const_mul (a:ℝ)
    rw [show (if d+1 = d+1+i then a else 0) = (if i=0 then a else 0) by
      split_ifs <;> first | rfl | omega, apply_ite Rat.cast, Rat.cast_zero, ite_mul,zero_mul]
    rw [mul_ite,mul_zero] at ht
    apply ht.congr'
    filter_upwards with q
    rw [act_monomial]
    ring

/-- The existing transfer lemma also applies to an arbitrary sequence.
At depth zero the local operator is multiplication by c_{g,0} ≠ 0. -/
private theorem lift_fit (hg : 0 < g) (hu : g ≤ K+1) (f a : ℕ → ℝ)
    (hf : Fit (fun q => prefactor g q * f q) a ((K+1-g)/2)) :
    (fun n => Deep.weight g f n / Leading.main n - piece (fun _ => a) K g n)
      =O[atTop] (fun n => x n ^ (K+1)) := by
  have hc : (Deep.coeff g 0:ℝ) ≠ 0 := by
    obtain ⟨v,hv⟩ := exists_local
    have hs := hv.diagonal_pos (g-1)
    rw [hv.diagonal,Nat.sub_add_cancel hg] at hs
    intro he
    simp [he] at hs
  let P := fun (_ q : ℕ) => f q / (Deep.coeff g 0:ℝ)
  have he (q : ℕ) : (Deep.coeff g 0:ℝ) * P g q = f q :=
    mul_div_cancel₀ _ hc
  have hf' : Fit (frozen P g g) a ((K+1-g)/2) := by
    have hs : frozen P g g = (fun q => prefactor g q * f q) := by
      funext q
      simp only [frozen,Nat.sub_self,Nat.zero_div,zero_add,sum_range_one,delta,he,prefactor]
    rw [hs]
    exact hf
  simpa only [Deep.row,Nat.sub_self,Nat.zero_div,zero_add,sum_range_one,delta,he] using
    (Power.row_fit (a:=fun _ => a) hg hu hf')

variable {h : ℕ → ℕ}

private theorem changed_piece (hh : 0 < h g) (b : Bool) (hg : 0 < g) (hu : g ≤ K+1)
    (hd : (K+1-g)/2 = d) (a : ℕ → ℝ) (hz : ∀ i < d+1, a i = 0)
    (ha : a (d+1) = ((changePoly (h g) (Deep.coeff g) d).coeff (d+1):ℝ) *
      (Leading.amplitude g * (Deep.Unsum.speed g/2)^(d+1))) (n : ℕ) :
    piece (fun _ => a) (K+1) g n =
      (profileCoeff h b K g - signedCoeff b K g) * w g n * x n^(K+1) := by
  rw [piece,profileCoeff,signedCoeff]
  by_cases hp : (K+2-g)%2=0
  · have hm : (K+1+1-g)/2=d+1 := by omega
    simp only [if_pos hp,hm]
    rw [sum_range_succ,sum_eq_zero (fun i hi => by
      rw [amplitude,hz _ (mem_range.mp hi),mul_zero,zero_mul,zero_mul,zero_mul]),
      zero_add,show g-1+2*(d+1)=K+1 by omega]
    suffices heu : Power.amplitude (fun _ => a) g (d+1) =
        term h b g (d+1) - signedTerm b g (d+1) by
      rw [heu]
    have hs : (Deep.Unsum.speed g/2)^(d+1) * (Real.sqrt g)^(d+1) =
        (Elementary.c * g/2)^(d+1) := by
      rw [←mul_pow,Deep.Unsum.speed,mul_div_right_comm,mul_assoc,←sq,
        Real.sq_sqrt (Nat.cast_nonneg g)]
      congr 1
      ring
    rw [amplitude,ha,change_top hh,Rat.cast_sub,term,signedTerm,factorRow,signedFactor]
    linear_combination
      (Power.factor g * (↑(coeff (h g) (Deep.coeff g) (d+1)) - ↑(Deep.coeff g (d+1))) *
        Leading.amplitude g) * hs
  · rw [if_neg hp,if_neg hp,sub_self,zero_mul,zero_mul]
    apply sum_eq_zero
    intro i hi
    have hi' := mem_range.mp hi
    rw [amplitude,hz i (by omega),mul_zero,zero_mul,zero_mul,zero_mul]

theorem row_profile (hh : 0 < h g) (b : Bool) (hg : g ∈ Icc 1 (K+1)) :
    (fun n => (Deep.row (K+1) (source b K) g n - row h (K+1) (source b K) g n) /
        Leading.main n - (profileCoeff h b K g - signedCoeff b K g) * w g n * x n^(K+1))
      =O[atTop] (fun n => x n^(K+2)) := by
  obtain ⟨gp,gu⟩ := mem_Icc.mp hg
  let d := (K+1-g)/2
  let p := changePoly (h g) (Deep.coeff g) d
  have hp : X^(d+1) ∣ p := transfer hh _ _
  obtain ⟨a,ha⟩ := source_fit b gp K (d+1) p
  obtain ⟨hz,hc⟩ := ha.at_order (poly_limit b gp (K:=K) (d:=d) rfl p hp)
  have ht := lift_fit (K:=K+1) gp (by omega) _ _ (ha.mono (by unfold d; omega))
  refine ht.congr_left fun n => ?_
  rw [changed_piece (h:=h) hh b gp gu (d:=d) rfl a hz hc]
  simp only [p,changePoly,map_sub,LinearMap.sub_apply,Pi.sub_apply,Deep.row,
    row,Deep.weight,act_trunc,d]
  split <;> ring

/-- The analytic leading profile is valid for every positive spacing.
Evenness is needed only at the separate noncancellation step. -/
theorem profile_law (hh : ∀ g : ℕ, 0 < g → 0 < h g) (b : Bool) (K : ℕ) : ProfileLaw h b K := by
  have hs := IsBigO.sum (s:=Icc 1 (K+1)) fun g hg => row_profile (h:=h) (hh g (mem_Icc.mp hg).1) b hg
  have he (n : ℕ) : profile h b K n - signedProfile b K n =
      ∑ g ∈ Icc 1 (K+1), (profileCoeff h b K g - signedCoeff b K g) * w g n := by
    rw [profile,signedProfile,←sum_sub_distrib,
      ←Nat.Icc_insert_succ_right (show 1 ≤ K+1+1 by omega),sum_insert (by simp)]
    have hout : profileCoeff h b K (K+2) = signedCoeff b K (K+2) := by
      simp only [profileCoeff,signedCoeff,Nat.sub_self,Nat.zero_div,term,signedTerm,
        coeff_zero,factorRow,signedFactor]
    rw [hout,sub_self,zero_add]
    exact sum_congr rfl fun _ _ => (sub_mul _ _ _).symm
  unfold ProfileLaw
  refine ((signed_main b K).add hs).congr_left fun n => ?_
  rw [sum_sub_distrib,←sum_div,←sum_mul,←he,sum_sub_distrib,
    signedApprox_eq,Deep.series,approx,series]
  change normalized n - (∑ g ∈ Icc 1 (K+1), Deep.row (K+1) (source b K) g n) /
      Leading.main n - signedProfile b K n * x n^(K+1) + _ = _
  ring
end
end A002956.EvenStep
