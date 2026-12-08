import WideSieve
import ProfileEstimate

namespace A002956.GeometricSieve
open Finset Filter Real Elementary Descent Records LiftedParts Sieve Euler SieveRates
open Deep.Saving (budget missing_linear)
noncomputable section
variable {n g q d b : ℕ} {ε δ σ : ℝ}

theorem short_types (he : admissible (16*ε)) (hg : 0<g) (h : Prepared ε d n) :
    (12*exp 1)*(t n g*↑(6*(16*height ε n g)*2 : ℕ)) ≤ exp (-1) := by
  have hc := c_pos
  have hn := h.base.pos
  rw [t,Nat.cast_mul,Nat.cast_mul,Nat.cast_mul,div_mul_eq_mul_div,← mul_div_assoc,
    div_le_iff₀ (by positivity)]
  apply le_trans _ (mul_le_mul_of_nonneg_right he.2 (sqrt_nonneg (n:ℝ)))
  have hr := (height_range h.base.ep hg n).1
  unfold width at hr
  convert mul_le_mul_of_nonneg_left hr
    (by positivity : (0:ℝ)≤(12*exp 1)*(c/2*12)*16) using 1 <;> norm_num <;> ring

theorem irregular_bound (he : admissible (16*ε)) (hg : 0<g) (hq : 0<q)
    (h : Prepared ε d (g*q)) (hr : Room g q b (height ε (g*q) g)) :
    (irregular g q b (height ε (g*q) g) : ℝ) ≤
    (Nat.card (Profile g b) * exp ((b:ℝ)*t (g*q) g)) *
      ((1+(↑(g*q):ℝ))*exp (-budget d (g*q))*Z (g*q)) := by
  let n := g*q
  let k := height ε n g
  let X := radius n g
  have hx := radius_mem h.base.pos hg
  have ht := t_pos h.base.pos hg
  have hz := zpos (g*q)
  have hp := product_pos (g:=g) hq ht
  have pos : 0<X := hx.1
  obtain ⟨ha,hb,_⟩ := inside_window hg h hr.height
  have hm : (smallTypes n q (6*(16*k))).card ≤ 12*(16*k*g) := by
    apply (small_card hq _).trans
    nlinarith [Nat.zero_le (g*k)]
  let B := ((smallTypes n q (6*(16*k))).card.choose (16*k*g):ℝ)*(1-X^(6*(16*k)*2))^(16*k*g)
  let L := ∑ i ∈ longTypes n q (k*k*g), X^size q i
  have hB : B ≤ exp (-budget d n) := by
    apply (missing_linear (J:=6*(16*k)*2) ht hm (short_types he hg h)).trans
    apply exp_le_exp.mpr
    apply neg_le_neg
    exact ha.trans (Nat.cast_le.mpr (Nat.mul_le_mul_right g (show k-1≤16*k by omega)))
  have hL : L ≤ n*exp (-budget d n) := (long ht).trans
    (mul_le_mul_of_nonneg_left (exp_le_exp.mpr (neg_le_neg hb)) (Nat.cast_nonneg _))
  have hsum : B+L ≤ (1+(n:ℝ))*exp (-budget d n) := by rw [add_mul,one_mul]; exact add_le_add hB hL
  have prod : productAt g q (t n g)/X^(q+b) ≤ Z n * exp ((b:ℝ)*t n g) := by
    apply (product_bound hg hq _).trans
    apply mul_le_mul_of_nonneg_left _ hz.le
    apply exp_le_exp.mpr
    rw [Nat.cast_add,add_sub_cancel_left]
    have hl := log_nonneg (show 1≤1+2/t n g by have hi : 0<t n g := ht; exact le_add_of_nonneg_right (by positivity))
    exact sub_le_self _ (by change 0 ≤ (g:ℝ)*(1/2*log (1+2/t n g)); positivity)
  have hi := Nat.cast_le (α:=ℝ) |>.mpr (inject hg hr)
  rw [Nat.cast_mul] at hi
  apply hi.trans
  apply (mul_le_mul_of_nonneg_left (refused_bound hq hx.1 hx.2) (Nat.cast_nonneg _)).trans
  rw [mul_div_assoc]
  have hi' := mul_le_mul hsum prod (div_pos hp (pow_pos pos _)).le (by positivity)
  apply (mul_le_mul_of_nonneg_left hi' (Nat.cast_nonneg _)).trans_eq
  unfold n
  ring

def regularHeight (ε : ℝ) (n g : ℕ) := 16*height ε n g
def regularCap (ε : ℝ) (n g : ℕ) := height ε n g * height ε n g * g

theorem row_rate_aux (he : admissible (16*ε)) (he' : ε≤1/4)
    (hd : 0<δ) (hde : 2*δ≤ε) (hs : 0<σ) (hds : 16*δ≤σ)
    (hp : ∀ᶠ n : ℕ in atTop, Prepared ε (reserve σ n) n) :
    ∀ᶠ n : ℕ in atTop, ∀ g q b : ℕ, 0<g → n=g*q → (g:ℝ)*(1+b) ≤ δ*√n →
      (Nat.card {a : Local (g*q) q b // ¬ Wide.Regular g q
        (regularHeight ε n g) (regularCap ε n g) a.val.val}:ℝ) ≤
        (1+n:ℝ) * Z n * exp (-(σ/4*√n)) := by
  filter_upwards [hp,reserve_bounds hs, profile_estimate hd,
    power_gap (by norm_num : (1/2:ℝ)<1) (384*ε)] with n h hb hpr hw
  rw [rpow_one,← sqrt_eq_rpow,mul_assoc] at hw
  intro g q b hg eq hwin
  subst n
  have hn := h.base.pos
  have hq := Nat.pos_of_mul_pos_left hn
  have hr := room_of_bounds h.base.ep he' hde hg hq hwin hw
  have hz := zpos (g*q)
  apply (irregular_bound he hg hq h hr).trans
  apply (mul_le_mul_of_nonneg_right (hpr g b hg hwin) (by positivity)).trans
  have hl : (0:ℝ)≤log ↑(g*q) := log_nonneg (by exact_mod_cast hn)
  have hcost : σ/2*√↑(g*q) ≤ budget (reserve σ (g*q)) (g*q) := by
    apply hb.2.trans
    unfold budget
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (by omega)) hl
  calc
    _ = (1+↑(g*q):ℝ)*Z (g*q) *
        exp (4*δ*√↑(g*q) + -budget (reserve σ (g*q)) (g*q)) := by rw [exp_add]; ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply exp_le_exp.mpr
      linarith [mul_le_mul_of_nonneg_right hds (sqrt_nonneg (↑(g*q):ℝ))]

end
end A002956.GeometricSieve
