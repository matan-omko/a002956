import A002956.MassScale
import Mathlib.NumberTheory.ZetaValues
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

namespace A002956.Euler
open Finset Real LiftedParts
noncomputable section

theorem kernel {x : ℝ} (hx : 0<x) :
    1/(exp x-1) + 1/2 * (1+x/2)⁻¹ ≤ 1/x := by
  have h := Real.sum_le_exp_of_nonneg hx.le 3
  norm_num [sum_range_succ,Nat.factorial] at h
  have hd : x*(1+x/2) ≤ exp x-1 := by linarith
  calc
    _ ≤ 1/(x*(1+x/2)) + 1/2 * (1+x/2)⁻¹ :=
      add_le_add_right (one_div_le_one_div_of_le (by positivity) hd) _
    _ = _ := by field_simp; ring

theorem geom (q : ℕ) {x : ℝ} (hx : 0<x) :
    (∑ j ∈ range q, (exp (-x))^(j+1)) ≤ 1/(exp x-1) := by
  have hd : 0 < exp x-1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr hx)
  rw [le_div_iff₀ hd,sum_mul]
  have eq (j : ℕ) : (exp (-x))^(j+1) * (exp x - 1) =
      (exp (-x))^j - (exp (-x))^(j+1) := by
    rw [mul_sub,mul_one,pow_succ,mul_assoc,Real.exp_neg,inv_mul_cancel₀ (Real.exp_pos x).ne',mul_one]
  simp_rw [eq]
  rw [sum_range_sub',pow_zero]
  exact sub_le_self _ (by positivity)

theorem frequency (q : ℕ) {t : ℝ} (ht : 0<t) (n : ℕ) :
    (∑ j ∈ range q, ((exp (-t))^(j+1))^(n+1)/((n:ℝ)+1)) +
      1/2 * (((1+t/2)⁻¹)^(n+1)/((n:ℝ)+1)) ≤ 1 / ((n:ℝ)+1)^2 / t := by
  have hp : 0<(n:ℝ)+1 := by positivity
  have hx := mul_pos hp ht
  have hb : 1+((n:ℝ)+1)*t/2 ≤ (1+t/2)^(n+1) := by
    simpa only [Nat.cast_add,Nat.cast_one,← mul_div_assoc] using
      one_add_mul_le_pow (show -2≤t/2 by linarith) (n+1)
  have hq : ((1+t/2)⁻¹)^(n+1) ≤ (1+((n:ℝ)+1)*t/2)⁻¹ := by
    rw [inv_pow]
    exact inv_anti₀ (by positivity) hb
  have hs := (add_le_add (geom q hx) (mul_le_mul_of_nonneg_left hq (by norm_num : (0:ℝ)≤1/2))).trans
    (kernel hx)
  have he (j : ℕ) : (exp (-t)^(j+1))^(n+1) = exp (-(((n:ℝ)+1)*t))^(j+1) := by
    rw [← pow_mul,mul_comm (j+1),pow_mul,← Real.exp_nat_mul,Nat.cast_add,Nat.cast_one,mul_neg]
  simp_rw [he]
  rw [← sum_div,← mul_div_assoc,← add_div]
  apply (div_le_div_of_nonneg_right hs hp.le).trans_eq
  rw [div_div,div_div]
  congr 1
  ring

theorem log_bound (q : ℕ) {t : ℝ} (ht : 0<t) :
    (∑ j ∈ range q, -Real.log (1-exp (-t)^(j+1))) +
      1/2 * Real.log (1+2/t) ≤ Real.pi^2/6/t := by
  have h1 : exp (-t)<1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hl (j : ℕ) (_ : j ∈ range q) :
      HasSum (fun n : ℕ => (exp (-t)^(j+1))^(n+1)/((n:ℝ)+1))
        (-Real.log (1-exp (-t)^(j+1))) := by
    apply Real.hasSum_pow_div_log_of_abs_lt_one
    rw [abs_of_pos (by positivity)]
    exact pow_lt_one₀ (by positivity) h1 (by omega)
  have hh := Real.hasSum_pow_div_log_of_abs_lt_one (show |(1+t/2)⁻¹| < 1 by
    rw [abs_of_pos (by positivity)]
    exact inv_lt_one_of_one_lt₀ (by linarith))
  rw [show 1-(1+t/2)⁻¹=(1+2/t)⁻¹ by field_simp; ring_nf; simp,Real.log_inv,neg_neg] at hh
  have hz := (hasSum_nat_add_iff' 1).mpr hasSum_zeta_two
  simp only [sum_range_one,Nat.cast_zero,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,
    zero_pow,div_zero,sub_zero,Nat.cast_add,Nat.cast_one] at hz
  exact hasSum_le (frequency q ht) ((hasSum_sum hl).add (hh.mul_left (1/2))) (hz.div_const t)

theorem sum_types {g q : ℕ} (hq : 0<q) (f : ℕ → ℝ) :
    (∑ i : Fin (g*q), f (size q i)) = g * ∑ j ∈ range q, f (j+1) := by
  let index (i : Fin (g*q)) : Fin q × Fin g :=
    (⟨size q i - 1,by have := size_bounds hq i; omega⟩,
      ⟨i.val/q,(Nat.div_lt_iff_lt_mul hq).mpr i.isLt⟩)
  have hi : Function.Injective index := by
    intro i j he
    have hc : i.val/q = j.val/q := congrArg (fun z : Fin q × Fin g => z.2.val) he
    have hw : size q i - 1 = size q j - 1 := congrArg (fun z : Fin q × Fin g => z.1.val) he
    have hmod : i.val%q=j.val%q := by
      have h1 := Nat.mod_lt i.val hq
      have h2 := Nat.mod_lt j.val hq
      unfold size at hw
      split_ifs at hw <;> omega
    apply Fin.ext
    rw [← Nat.mod_add_div i.val q,hmod,hc,Nat.mod_add_div]
  let e := Equiv.ofBijective index ((Fintype.bijective_iff_injective_and_card index).mpr
    ⟨hi,by simp [Nat.mul_comm]⟩)
  have h : (∑ i : Fin (g*q), f (size q i)) = ∑ j : Fin q × Fin g, f (j.1.val+1) := by
    rw [← Equiv.sum_comp e (fun j => f (j.1.val+1))]
    apply sum_congr rfl
    intro i _
    change _ = f (size q i - 1 + 1)
    rw [Nat.sub_add_cancel (size_bounds hq i).1]
  rw [h,Fintype.sum_prod_type,← Fin.sum_univ_eq_sum_range (fun j => f (j+1)) q,mul_sum]
  simp

def productAt (g q : ℕ) (t : ℝ) :=
  ∏ i : Fin (g*q), (1-exp (-t)^(size q i))⁻¹

theorem product_pos {g q : ℕ} (hq : 0<q) {t : ℝ} (ht : 0<t) :
    0 < productAt g q t := by
  apply prod_pos
  intro i _
  exact inv_pos.mpr (sub_pos.mpr (pow_lt_one₀ (exp_pos _).le
    (exp_lt_one_iff.mpr (neg_lt_zero.mpr ht)) (size_bounds hq i).1.ne'))

theorem product_log {g q : ℕ} (hq : 0<q) {t : ℝ} (ht : 0<t) :
    log (productAt g q t) + g * (1/2 * log (1+2/t)) ≤ g * (Real.pi^2/6/t) := by
  rw [productAt,Real.log_prod]
  · simp_rw [Real.log_inv]
    rw [sum_types hq (fun j => -Real.log (1-exp (-t)^j)),← mul_add]
    exact mul_le_mul_of_nonneg_left (log_bound q ht) (by positivity)
  · intro i _
    exact (inv_pos.mpr (sub_pos.mpr (pow_lt_one₀ (exp_pos _).le
      (exp_lt_one_iff.mpr (neg_lt_zero.mpr ht)) (size_bounds hq i).1.ne'))).ne'


open Elementary Descent

def t (n g : ℕ) := c/2 * g / Real.sqrt n
def radius (n g : ℕ) := exp (-t n g)

theorem t_pos {n g : ℕ} (hn : 0<n) (hg : 0<g) : 0<t n g := by
  have := c_pos
  unfold t
  positivity

theorem radius_mem {n g : ℕ} (hn : 0<n) (hg : 0<g) :
    0<radius n g ∧ radius n g<1 :=
  ⟨exp_pos _,exp_lt_one_iff.mpr (neg_lt_zero.mpr (t_pos hn hg))⟩

theorem optimum {g q : ℕ} (hg : 0<g) (hq : 0<q) :
    (g:ℝ)*(Real.pi^2/6/t (g*q) g) + q*t (g*q) g = c*Real.sqrt ↑(g*q) := by
  have hn := Nat.mul_pos hg hq
  have hs : 0 < Real.sqrt ↑(g*q) := by positivity
  have hc := c_pos
  have h : Real.pi^2/6=(c/2)^2 := by
    unfold c
    rw [div_pow,div_pow,mul_pow,Real.sq_sqrt (by norm_num)]
    ring
  rw [h,t]
  have he := Real.sq_sqrt (show (0:ℝ)≤↑(g*q) by positivity)
  have he2 : Real.sqrt ↑(g*q) ^ 2 = (g:ℝ)*q := he.trans (Nat.cast_mul _ _)
  have gp : (0:ℝ)<g := by exact_mod_cast hg
  field_simp only [hs.ne',hc.ne',gp.ne',show (2:ℝ)≠0 by norm_num]
  ring_nf
  rw [he2]
  ring

theorem product_bound {g q : ℕ} (hg : 0<g) (hq : 0<q) (s : ℕ) :
    productAt g q (t (g*q) g) / radius (g*q) g ^ s ≤
      Z (g*q) * exp (((s:ℝ)-q)*t (g*q) g - g*(1/2*log (1+2/t (g*q) g))) := by
  have ht := t_pos (Nat.mul_pos hg hq) hg
  have hd := (radius_mem (Nat.mul_pos hg hq) hg).1
  have hp := product_pos (g:=g) hq ht
  apply Real.log_le_log_iff (by positivity) (mul_pos (zpos _) (exp_pos _)) |>.mp
  rw [Real.log_div hp.ne' (by positivity),Real.log_pow,radius,Real.log_exp,
    Real.log_mul (zpos _).ne' (exp_pos _).ne',Z,Real.log_exp,Real.log_exp]
  linarith [product_log (g:=g) hq ht,optimum hg hq]

end
end A002956.Euler
