import A002956.CoreParameters
import A002956.DeepCount

namespace A002956.Deep.Saving
open Filter Asymptotics Finset Elementary Descent Euler LiftedParts Real SieveRates
noncomputable section

/-- Four extra powers pay for the two finite sums, the orienting
totient and the linear factor in the union bound. The scrap cost pays
for the choices of exceptional labels. -/
def budget (d n : ℕ) := ((3*scrap n+(d+4) : ℕ):ℝ)*log n

theorem budget_le (d : ℕ) {a C : ℝ} (ha : 1/2-1/128<a) (hc : 0<C) :
    ∀ᶠ n : ℕ in atTop, budget d n ≤ C*(n:ℝ)^a := by
  have hd : 0 < (d:ℝ)+1 := by positivity
  filter_upwards [charge_le ha (div_pos hc hd),eventually_gt_atTop (0:ℕ)] with n h hn
  have h1 : (1:ℝ)≤n := by exact_mod_cast hn
  have ht : (3*(scrap n:ℝ)+(d+4)) ≤ ((d:ℝ)+1)*(3*scrap n+8) := by
    nlinarith [mul_nonneg (Nat.cast_nonneg d : (0:ℝ)≤d) (Nat.cast_nonneg (scrap n) : (0:ℝ)≤scrap n)]
  calc
    _ ≤ ((d:ℝ)+1)*charge n := by
      unfold budget charge
      push_cast
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right ht (log_nonneg h1)
    _ ≤ ((d:ℝ)+1)*(C/((d:ℝ)+1)*(n:ℝ)^a) := mul_le_mul_of_nonneg_left h hd.le
    _ = _ := by field_simp

structure Prepared (d n : ℕ) : Prop where
  base : SieveRates.Ready n
  direct : budget d n ≤ (1/8)*R n
  gap : budget d n ≤ c/8*√n
  large : budget d n ≤ 1/c*√n
  deep : budget d n ≤ c/8*((R n)^2/√n)

theorem prepared (d : ℕ) : ∀ᶠ n : ℕ in atTop, Prepared d n := by
  have hc := c_pos
  filter_upwards [SieveRates.ready,
    budget_le d (by norm_num : (1/2-1/128:ℝ)<1/2-1/420) (by norm_num : (0:ℝ)<1/8),
    budget_le d (by norm_num : (1/2-1/128:ℝ)<1/2) (show 0<c/8 by positivity),
    budget_le d (by norm_num : (1/2-1/128:ℝ)<1/2) (show 0<1/c by positivity),
    budget_le d (by norm_num : (1/2-1/128:ℝ)<(1/2-1/420)*(2:ℕ)-1/2)
      (show 0<c/8 by positivity)] with n hn hd hg hl he
  have hp := hn.pos
  rw [rpow_sub (by positivity),rpow_mul_natCast (by positivity)] at he
  simp only [← sqrt_eq_rpow] at hg hl he
  exact ⟨hn,hd,hg,hl,he⟩

variable {d : ℕ}

theorem outside_window {g q s : ℕ} (hg : 0<g) (hq : 0<q) (hs : s≤q) (h : Prepared d (g*q))
    (hw : ¬ CoreTypes.Window g q (heights (g*q) g) s) :
    ((s:ℝ)-q)*t (g*q) g - g*(1/2*log (1+2/t (g*q) g)) ≤ -budget d (g*q) := by
  have hc := c_pos
  have hn := h.base.pos
  have hp : 0<√↑(g*q) := by positivity
  have ht := t_pos hn hg
  have gp : (0:ℝ)<g := by exact_mod_cast hg
  have hz : 0≤1/2*log (1+2/t (g*q) g) :=
    (by positivity : 0≤1/(2+t (g*q) g)).trans (saving_log ht)
  by_cases hh : 2≤heights (g*q) g
  · have hr := height_room hg h.base
    have hsq : 4*s≤3*q := by unfold CoreTypes.Window at hw; omega
    have hs' : (4:ℝ)*s≤3*q := by exact_mod_cast hsq
    have eq : (q:ℝ)*t (g*q) g = c/2*√↑(g*q) := by
      rw [t,← mul_div_assoc,div_eq_iff hp.ne',mul_assoc (c/2),← sq,
        Real.sq_sqrt (by positivity),Nat.cast_mul]
      ring
    linarith [mul_nonneg gp.le hz,mul_le_mul_of_nonneg_right hs' ht.le,h.gap]
  · have hr := (height_range hg (g*q)).2
    have hs' : (heights (g*q) g:ℝ)+1≤2 := by exact_mod_cast (show heights (g*q) g+1≤2 by omega)
    have hu : budget d (g*q)*t (g*q) g ≤ g/2 := by
      apply (mul_le_mul_of_nonneg_right h.large ht.le).trans_eq
      rw [t]
      field_simp; ring
    have hd : budget d (g*q) ≤ g*(1/2*log (1+2/t (g*q) g)) := by
      apply le_trans _ (mul_le_mul_of_nonneg_left (saving_log ht) gp.le)
      rw [← mul_div_assoc,mul_one,le_div_iff₀ (by positivity)]
      linarith [h.direct,mul_le_mul_of_nonneg_left hs' gp.le]
    have hh' : (s:ℝ)≤q := by exact_mod_cast hs
    linarith [mul_le_mul_of_nonneg_right hh' ht.le]

/-- The factorial in the binomial coefficient makes the dependence on D linear. -/
theorem missing_linear {N r J D : ℕ} {u : ℝ} (hu : 0<u) (hn : N≤D*r)
    (he : (D:ℝ)*exp 1*(u*J)≤exp (-1)) :
    (N.choose r:ℝ)*(1-exp (-u)^J)^r ≤ exp (-(r:ℝ)) := by
  have hb : (N.choose r:ℝ) ≤ ((D:ℝ)*exp 1)^r := by
    apply (Nat.choose_le_pow_div (α:=ℝ) r N).trans
    have h : (N:ℝ) ≤ (D:ℝ)*r := by exact_mod_cast hn
    calc
      _ ≤ ((D:ℝ)*r)^r / r.factorial := by gcongr
      _ = (D:ℝ)^r * ((r:ℝ)^r / r.factorial) := by rw [mul_pow,mul_div_assoc]
      _ ≤ (D:ℝ)^r * exp r := by gcongr; exact pow_div_factorial_le_exp _ (by positivity) _
      _ = _ := by rw [mul_pow,← exp_nat_mul,mul_one]
  have hp : 0≤1-exp (-u)^J :=
    sub_nonneg.mpr (pow_le_one₀ (exp_pos _).le (exp_le_one_iff.mpr (by linarith)))
  have hi : 1-exp (-u)^J ≤ u*J := by
    rw [← exp_nat_mul]
    linarith [Real.add_one_le_exp ((J:ℝ)* (-u))]
  calc
    _ ≤ ((D:ℝ)*exp 1)^r*(u*J)^r := by gcongr
    _ = ((D:ℝ)*exp 1*(u*J))^r := by rw [mul_pow _ (u*J)]
    _ ≤ exp (-1)^r := by gcongr
    _ = _ := by rw [← exp_nat_mul]; ring_nf

theorem inside_window {n g : ℕ} (hg : 0<g) (h : Prepared d n) (hh : 2≤heights n g) :
    budget d n ≤ ↑((heights n g-1)*g : ℕ) ∧
    budget d n ≤ t n g*↑(heights n g*heights n g*g : ℕ) ∧
    (12*exp 1)*(t n g*↑(6*heights n g*2 : ℕ)) ≤ exp (-1) := by
  have hn := h.base.pos
  have hc := c_pos
  have hr := (height_range hg n).2
  have hh' : (2:ℝ)≤heights n g := by exact_mod_cast hh
  have gp : (0:ℝ)<g := by exact_mod_cast hg
  have hp : 0≤R n := by unfold R; positivity
  have hq : R n ≤ 2*(g:ℝ)*heights n g := by
    nlinarith [mul_le_mul_of_nonneg_left hh' gp.le]
  refine ⟨?_,?_,?_⟩
  · rw [Nat.cast_mul,Nat.cast_sub (by omega),Nat.cast_one]
    linarith [h.direct,mul_le_mul_of_nonneg_left hh' gp.le]
  · apply h.deep.trans
    have he := pow_le_pow_left₀ hp hq 2
    rw [t,Nat.cast_mul,Nat.cast_mul,← mul_div_assoc (c/8),div_mul_eq_mul_div _ (√↑n)]
    apply div_le_div_of_nonneg_right _ (by positivity)
    convert mul_le_mul_of_nonneg_left he (by positivity : (0:ℝ)≤c/8) using 1; ring
  · rw [t,Nat.cast_mul,Nat.cast_mul,div_mul_eq_mul_div,← mul_div_assoc,
      div_le_iff₀ (by positivity)]
    apply le_trans _ h.base.small
    convert mul_le_mul_of_nonneg_left (height_range hg n).1
      (by positivity : (0:ℝ)≤(12*exp 1)*(c/2*12)) using 1
    norm_num
    ring

end
end A002956.Deep.Saving

namespace A002956.Deep
open Filter Asymptotics Finset Elementary Descent Euler LiftedParts Real CoreTypes SieveRates
noncomputable section
namespace Saving

def envelope (d n : ℕ) := (1+(n:ℝ))*exp (-budget d n)*Z n

variable {d : ℕ}

theorem loss_reduction {g q s : ℕ} (hg : 0<g) (hq : 0<q) (hs : s≤q) (h : Prepared d (g*q)) :
    ((loss (g*q) g q (heights (g*q) g) s).card:ℝ) ≤ envelope d (g*q) := by
  have hr := radius_mem h.base.pos hg
  have ht := t_pos h.base.pos hg
  have hz := zpos (g*q)
  have hp := product_pos (g:=g) hq ht
  let n := g*q
  let H := heights n g
  let X := radius n g
  have pos : 0<X := hr.1
  apply (loss_bound hq hr.1 hr.2).trans
  unfold lossBound
  dsimp only
  rw [mul_div_assoc]
  split
  · next hw =>
    let r := (H-1)*g
    let B := ((smallTypes n q (6*H)).card.choose r:ℝ)*(1-X^(6*H*2))^r
    let L := ∑ i ∈ longTypes n q (H*H*g), X^size q i
    have hh : 2≤H := hw.1
    obtain ⟨ha,hb,hc⟩ := inside_window hg h hh
    have hm : (smallTypes n q (6*H)).card ≤ 12*r := by
      apply (small_card hq _).trans
      have hl := Nat.mul_le_mul_left g (show 6*H≤12*(H-1) by omega)
      unfold r
      exact hl.trans_eq (by ring)
    have hm' : B ≤ exp (-budget d n) := (missing_linear (J:=6*H*2) ht hm (by simpa using hc)).trans (exp_le_exp.mpr (neg_le_neg ha))
    have hl' : L ≤ n*exp (-budget d n) := (long ht).trans
      (mul_le_mul_of_nonneg_left (exp_le_exp.mpr (neg_le_neg hb)) (Nat.cast_nonneg _))
    have hmL : B+L ≤ (1+(n:ℝ))*exp (-budget d n) := by rw [add_mul,one_mul]; exact add_le_add hm' hl'
    have hprod : productAt g q (t n g)/X^s ≤ Z n := by
      apply (product_bound hg hq s).trans
      apply mul_le_of_le_one_right hz.le
      apply exp_le_one_iff.mpr
      have ht' : (s:ℝ)≤q := by exact_mod_cast hs
      have hl := log_nonneg (show 1≤1+2/t n g by have hi : 0<t n g := ht; exact le_add_of_nonneg_right (by positivity))
      exact sub_nonpos.mpr ((mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ht') ht.le).trans
        (by change 0 ≤ (g:ℝ)*(1/2*log (1+2/t n g)); positivity))
    exact mul_le_mul hmL hprod (div_pos hp (pow_pos pos _)).le (by positivity)
  · next hw =>
    rw [one_mul]
    apply (product_bound hg hq s).trans
    apply le_trans (mul_le_mul_of_nonneg_left (exp_le_exp.mpr (outside_window hg hq hs h hw)) hz.le)
    rw [envelope,mul_comm (Z _),mul_assoc]
    exact le_mul_of_one_le_left (by positivity) (by exact le_add_of_nonneg_right (by positivity))

theorem fail_reduction {n : ℕ} (h : Prepared d n) :
    (Near.failCount n (scrap n) (heights n):ℝ) ≤ 4*(Z n/(n:ℝ)^d) := by
  have hn := h.base.pos
  have hn1 : (1:ℝ)≤n := by exact_mod_cast hn
  have np : (0:ℝ)<n := by positivity
  have hp := zpos n
  have hl : 0≤envelope d n := by unfold envelope; positivity
  have one (g : ℕ) (hg : g∈n.divisors) :
      (∑ s ∈ range (n/g+1), ((loss n g (n/g) (heights n g) s).card:ℝ)) ≤
        (2*n:ℝ)*envelope d n := by
    have gp := Nat.pos_of_mem_divisors hg
    have hd := Nat.dvd_of_mem_divisors hg
    apply le_trans (sum_le_card_nsmul _ _ (envelope d n) ?_)
    · rw [nsmul_eq_mul,card_range]
      apply mul_le_mul_of_nonneg_right _ hl
      exact_mod_cast (show n/g+1 ≤ 2*n by have := Nat.div_le_self n g; omega)
    intro s hs
    have ha := Nat.le_of_lt_succ (mem_range.mp hs)
    obtain ⟨q,rfl⟩ := hd
    rw [Nat.mul_div_cancel_left _ gp] at ha ⊢
    exact loss_reduction gp (Nat.pos_of_mul_pos_left hn) ha h
  have ext : (∑ g ∈ n.divisors, ∑ s ∈ range (n/g+1),
      ((loss n g (n/g) (heights n g) s).card:ℝ)) ≤ (n:ℝ)*(2*n*envelope d n) := by
    apply le_trans (sum_le_card_nsmul _ _ _ one)
    rw [nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.card_divisors_le_self n) (by positivity)
  have ht : (n.totient:ℝ)≤n := by exact_mod_cast Nat.totient_le n
  have he : exp (-budget d n) = ((n:ℝ)^(3*scrap n)*n^(d+4))⁻¹ := by
    rw [exp_neg,budget,exp_nat_mul,exp_log np,pow_add]
  have he' : envelope d n ≤ 2*n * (((n:ℝ)^(3*scrap n)*n^(d+4))⁻¹)*Z n := by
    rw [envelope,he]
    gcongr
    linarith
  unfold Near.failCount
  push_cast
  calc
    _ ≤ (n:ℝ)*(n^(3*scrap n)*(n*(2*n*envelope d n))) := by gcongr
    _ ≤ (n:ℝ)*(n^(3*scrap n)*(n*(2*n*(2*n * (((n:ℝ)^(3*scrap n)*n^(d+4))⁻¹)*Z n)))) := by gcongr
    _ = _ := by rw [pow_add (n:ℝ) d 4]; field_simp; ring

end Saving

/-- For every fixed d the core failure count saves d powers of n on the
exponential scale, with the same windows and scrap cutoff for every d. -/
theorem failed_rate (d : ℕ) :
    (fun n => (Near.failCount n (scrap n) (heights n):ℝ)) =O[atTop]
      (fun n : ℕ => Z n/(n:ℝ)^d) := by
  apply isBigO_iff.mpr
  refine ⟨4,?_⟩
  filter_upwards [Saving.prepared d] with n hn
  have := zpos n
  rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (by positivity),abs_of_nonneg (by positivity)]
  exact Saving.fail_reduction hn

end
end A002956.Deep

namespace A002956.Deep
open Filter Asymptotics Finset Elementary Descent Euler LiftedParts Real SieveRates
noncomputable section
namespace Saving

/-- The small-type and long-type penalties both dominate any fixed
multiple of log n. The sieve itself does not depend on this multiple. -/
theorem log_window {s g : ℕ} (hs : 0<s) (hg : 0<g) :
    ∀ᶠ n : ℕ in atTop, (s:ℝ)*log n ≤ t n g*↑(k n^3) ∧ (s:ℝ)*log n ≤ ↑(k n^2) := by
  have hc := c_pos
  let D : ℝ := c/2*g
  have hd : 0<D := by unfold D; positivity
  have hp : 0<(s:ℝ) := by exact_mod_cast hs
  filter_upwards [k_lower,eventually_gt_atTop (0:ℕ),
    log_gap (by norm_num : (0:ℝ)<9/50*(3:ℕ)-1/2) (show 0<D/(8*s) by positivity),
    log_gap (by norm_num : (0:ℝ)<9/50*(2:ℕ)) (show 0<(1:ℝ)/(4*s) by positivity)]
    with n hk hn hl hr
  rw [rpow_sub (by positivity),rpow_mul_natCast (by positivity),← sqrt_eq_rpow] at hl
  rw [rpow_mul_natCast (by positivity)] at hr
  rw [Nat.cast_pow,Nat.cast_pow]
  constructor
  · calc
      _ ≤ s*(D/(8*s)*(((n:ℝ)^(9/50:ℝ))^3/√n)) := mul_le_mul_of_nonneg_left hl hp.le
      _ = t n g * ((n:ℝ)^(9/50:ℝ)/2)^3 := by unfold t D; field_simp; ring
      _ ≤ _ := by have := t_pos hn hg; gcongr; exact hk.1
  · calc
      _ ≤ s*((1:ℝ)/(4*s)*((n:ℝ)^(9/50:ℝ))^2) := mul_le_mul_of_nonneg_left hr hp.le
      _ = ((n:ℝ)^(9/50:ℝ)/2)^2 := by field_simp; ring
      _ ≤ _ := pow_le_pow_left₀ (by positivity) hk.1 _

theorem exp_estimate {n s : ℕ} (hn : 0<n) {u : ℝ} (hu : (s:ℝ)*log n ≤ u) :
    exp (-u) ≤ 1/(n:ℝ)^s := by
  rw [exp_neg,← one_div]
  apply one_div_le_one_div_of_le (by positivity)
  simpa only [exp_nat_mul,exp_log (by positivity : 0<(n:ℝ))] using exp_le_exp.mpr hu

theorem part_rate (d : ℕ) {g : ℕ} (hg : 0<g) (b : ℕ) :
    part g b =O[atTop] (fun n : ℕ => Z n/(n:ℝ)^d) := by
  let A := ((Nat.card (KernelCode g) * partitions g b : ℕ):ℝ)
  have ha : 0≤A := by unfold A; positivity
  have he : 0<excess g b := exp_pos _
  apply isBigO_iff.mpr
  refine ⟨2*A*excess g b,?_⟩
  filter_upwards [base_small g,log_window (s:=d+2) (by omega) hg,eventually_gt_atTop (0:ℕ)] with n hsmall hdeep hn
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
    have hb : B ≤ 1/(n:ℝ)^(d+2) := (missing ht hM hsmall).trans (exp_estimate hn hdeep.2)
    have hl : L ≤ n*(1/(n:ℝ)^(d+2)) := (long ht).trans
      (mul_le_mul_of_nonneg_left (exp_estimate hn hdeep.1) (Nat.cast_nonneg _))
    have hp : P≤Z n*excess g b := shift_bound hg hq b
    have hv : (q.totient:ℝ)≤n := by
      exact_mod_cast (Nat.totient_le q).trans (Nat.le_mul_of_pos_left q hg)
    have hn1 : (1:ℝ)≤n := by exact_mod_cast hn
    have hn' : (0:ℝ)<n := by linarith
    have hab : B+L ≤ 2*n*(1/(n:ℝ)^(d+2)) := by
      linarith [mul_le_mul_of_nonneg_right hn1 (by positivity : 0≤1/(n:ℝ)^(d+2))]
    have hz := zpos n
    rw [part,if_pos (dvd_mul_right g q),Nat.mul_div_cancel_left _ hg,rowSieve,sieveBound,
      mul_div_assoc]
    change ‖(q.totient:ℝ)*(A*((B+L)*P))‖ ≤ 2*A*excess g b*‖Z n/(n:ℝ)^d‖
    rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (by positivity),abs_of_nonneg (by positivity)]
    calc
      _ ≤ (n:ℝ)*(A*((2*n*(1/(n:ℝ)^(d+2)))*(Z n*excess g b))) := by gcongr
      _ = _ := by rw [pow_add (n:ℝ) d 2]; field_simp; ring
  · rw [part,if_neg hd,norm_zero]; positivity

end Saving

/-- A finite union of the retained rows, with arbitrary fixed truncation L,
has a duplicate count negligible to every polynomial order. -/
theorem duplicate_rate (L d : ℕ) :
    (fun n => duplicateBound L n (4*k n^2) (k n^3) (k n^2) (radius n)) =O[atTop]
      (fun n : ℕ => Z n/(n:ℝ)^d) := by
  have eq (n : ℕ) : duplicateBound L n (4*k n^2) (k n^3) (k n^2) (radius n) =
      ∑ g ∈ Icc 1 L, ∑ b : kept L g, part g b.val n := by
    unfold duplicateBound
    rw [sum_coe_sort (divisors L n) (fun g => ((n/g).totient:ℝ) *
      ∑ b : kept L g, rowSieve g (n/g) b.val (4*k n^2) (k n^3) (k n^2) (radius n g)),
      divisors,sum_filter]
    apply sum_congr rfl
    intro g _
    by_cases h : g∣n <;> simp [part,h,mul_sum]
  simp_rw [eq]
  apply IsBigO.sum
  intro g hg
  exact IsBigO.sum (fun b _ => Saving.part_rate d (mem_Icc.mp hg).1 b.val)

end
end A002956.Deep
