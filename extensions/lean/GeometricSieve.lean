import A002956.DeepLocalization

/-! A sieve at a fixed fraction of the square-root scale. The weight saved
by a bad positive core is exponential even after coding the exceptional
labels. All constants are independent of the divisor and positive mass. -/

namespace A002956.GeometricSieve
open Filter Asymptotics Finset Elementary Descent Euler LiftedParts Real CoreTypes SieveRates
open Deep.Saving (budget budget_le envelope missing_linear)
noncomputable section

def width (ε : ℝ) (n : ℕ) := ε * √(n : ℝ)
def height (ε : ℝ) (n g : ℕ) := ⌊width ε n⌋₊ / g

def admissible (ε : ℝ) := 0 < ε ∧ (12*exp 1)*(c/2*12)*ε ≤ exp (-1)

theorem exists_admissible : ∃ ε, admissible ε := by
  have hc := c_pos
  refine ⟨exp (-1) / ((12 * exp 1) * (c/2*12)), by positivity, ?_⟩
  exact (mul_div_cancel₀ _ (by positivity)).le

variable {ε σ : ℝ} {d : ℕ}

structure Ready (ε : ℝ) (n : ℕ) : Prop where
  pos : 0<n
  ep : 0<ε
  room : 36*width ε n ≤ n
  small : (12*exp 1)*(c/2*12)*width ε n ≤ exp (-1)*√n

structure Prepared (ε : ℝ) (d n : ℕ) : Prop where
  base : Ready ε n
  direct : budget d n ≤ (1/8)*width ε n
  gap : budget d n ≤ c/8*√n
  large : budget d n ≤ 1/c*√n
  deep : budget d n ≤ c/8*((width ε n)^2/√n)

/-- A power of n whose logarithm lies between σ√n/2 and σ√n eventually. -/
def reserve (σ : ℝ) (n : ℕ) := ⌊σ*√(n:ℝ)/log n⌋₊

theorem reserve_bounds (hs : 0<σ) :
    ∀ᶠ n : ℕ in atTop, budget (reserve σ n) n ≤ 2*σ*√n ∧
      σ/2*√n ≤ (reserve σ n:ℝ)*log n := by
  filter_upwards [budget_le 0 (by norm_num : (1/2-1/128:ℝ)<1/2) hs,
    log_gap (by norm_num : (0:ℝ)<1/2) (show 0<σ/2 by positivity),
    eventually_gt_atTop (1:ℕ)] with n hb hg hn
  rw [← sqrt_eq_rpow] at hb hg
  have hl := log_pos (show (1:ℝ)<n by exact_mod_cast hn)
  have h₁ : (reserve σ n:ℝ)*log n ≤ σ*√n :=
    (le_div_iff₀ hl).mp (Nat.floor_le (by positivity))
  have h₂ : σ*√n < ((reserve σ n:ℝ)+1)*log n :=
    (div_lt_iff₀ hl).mp (Nat.lt_floor_add_one _)
  have eq : budget (reserve σ n) n = budget 0 n + (reserve σ n:ℝ)*log n := by
    unfold budget
    push_cast
    ring
  constructor <;> linarith

theorem prepared (he : admissible ε) :
    ∃ σ : ℝ, 0<σ ∧ σ/2 ≤ c/40 ∧
      ∀ᶠ n : ℕ in atTop, Prepared ε (reserve σ n) n := by
  have hc := c_pos
  have hep := he.1
  let σ := min (min (ε/16) (c/40)) (min ((1/c)/2) (c/16*ε^2))
  have hs : 0<σ := by unfold σ; positivity
  have h₁ : σ ≤ ε/16 := (min_le_left _ _).trans (min_le_left _ _)
  have h₂ : σ ≤ c/40 := (min_le_left _ _).trans (min_le_right _ _)
  have h₃ : σ ≤ (1/c)/2 := (min_le_right _ _).trans (min_le_left _ _)
  have h₄ : σ ≤ c/16*ε^2 := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨σ,hs,by linarith,?_⟩
  filter_upwards [reserve_bounds hs, eventually_gt_atTop (0:ℕ),
    power_gap (by norm_num : (1/2:ℝ)<1) (36*ε)] with n hb hn hr
  rw [rpow_one,← sqrt_eq_rpow,mul_assoc] at hr
  have hn' : 0 < √(n:ℝ) := by positivity
  refine ⟨⟨hn,hep,hr,?_⟩,hb.1.trans ?_,hb.1.trans ?_,hb.1.trans ?_,hb.1.trans ?_⟩
  · rw [width,← mul_assoc]
    exact mul_le_mul_of_nonneg_right he.2 hn'.le
  · rw [width,← mul_assoc (1/8:ℝ)]
    exact mul_le_mul_of_nonneg_right (by linarith) hn'.le
  · exact mul_le_mul_of_nonneg_right (by linarith) hn'.le
  · exact mul_le_mul_of_nonneg_right (by linarith) hn'.le
  · rw [width,mul_pow,
      show ε^2*√(n:ℝ)^2/√(n:ℝ) = ε^2*√(n:ℝ) by rw [sq (√(n:ℝ)),← mul_assoc,mul_div_cancel_right₀ _ hn'.ne'],
      ← mul_assoc (c/8)]
    exact mul_le_mul_of_nonneg_right (by linarith) hn'.le

theorem height_range (he : 0<ε) {g : ℕ} (hg : 0<g) (n : ℕ) :
    (g:ℝ)*height ε n g ≤ width ε n ∧ width ε n < (g:ℝ)*(height ε n g+1) := by
  let v := ⌊width ε n⌋₊
  have hv : (v:ℝ)≤width ε n := Nat.floor_le (by unfold width; positivity)
  have hv' : width ε n < (v:ℝ)+1 := Nat.lt_floor_add_one _
  refine ⟨le_trans ?_ hv,hv'.trans_le ?_⟩
  · exact_mod_cast Nat.mul_div_le v g
  · exact_mod_cast Nat.lt_mul_div_succ v hg

theorem height_room {g q : ℕ} (hg : 0<g) (h : Ready ε (g*q)) :
    36*height ε (g*q) g ≤ q := by
  apply Nat.le_of_mul_le_mul_left _ hg
  have he := (mul_le_mul_of_nonneg_left (height_range h.ep hg (g*q)).1
    (by norm_num : (0:ℝ)≤36)).trans h.room
  rw [← mul_assoc,mul_comm (36:ℝ),mul_assoc] at he
  exact_mod_cast he

theorem outside_window {g q s : ℕ} (hg : 0<g) (hq : 0<q) (hs : s≤q) (h : Prepared ε d (g*q))
    (hw : ¬ CoreTypes.Window g q (height ε (g*q) g) s) :
    ((s:ℝ)-q)*t (g*q) g - g*(1/2*log (1+2/t (g*q) g)) ≤ -budget d (g*q) := by
  have hc := c_pos
  have hn := h.base.pos
  have hp : 0<√↑(g*q) := by positivity
  have ht := t_pos hn hg
  have gp : (0:ℝ)<g := by exact_mod_cast hg
  have hz : 0≤1/2*log (1+2/t (g*q) g) :=
    (by positivity : 0≤1/(2+t (g*q) g)).trans (saving_log ht)
  by_cases hh : 2≤height ε (g*q) g
  · have hr := height_room hg h.base
    have hsq : 4*s≤3*q := by unfold CoreTypes.Window at hw; omega
    have hs' : (4:ℝ)*s≤3*q := by exact_mod_cast hsq
    have eq : (q:ℝ)*t (g*q) g = c/2*√↑(g*q) := by
      rw [t,← mul_div_assoc,div_eq_iff hp.ne',mul_assoc (c/2),← sq,
        Real.sq_sqrt (by positivity),Nat.cast_mul]
      ring
    linarith [mul_nonneg gp.le hz,mul_le_mul_of_nonneg_right hs' ht.le,h.gap]
  · have hr := (height_range h.base.ep hg (g*q)).2
    have hs' : (height ε (g*q) g:ℝ)+1≤2 := by exact_mod_cast (show height ε (g*q) g+1≤2 by omega)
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


theorem inside_window {n g : ℕ} (hg : 0<g) (h : Prepared ε d n) (hh : 2≤height ε n g) :
    budget d n ≤ ↑((height ε n g-1)*g : ℕ) ∧
    budget d n ≤ t n g*↑(height ε n g*height ε n g*g : ℕ) ∧
    (12*exp 1)*(t n g*↑(6*height ε n g*2 : ℕ)) ≤ exp (-1) := by
  have hn := h.base.pos
  have hc := c_pos
  have hr := (height_range h.base.ep hg n).2
  have hh' : (2:ℝ)≤height ε n g := by exact_mod_cast hh
  have gp : (0:ℝ)<g := by exact_mod_cast hg
  have hp : 0≤width ε n := by have := h.base.ep; unfold width; positivity
  have hq : width ε n ≤ 2*(g:ℝ)*height ε n g := by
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
    convert mul_le_mul_of_nonneg_left (height_range h.base.ep hg n).1
      (by positivity : (0:ℝ)≤(12*exp 1)*(c/2*12)) using 1
    norm_num
    ring


theorem loss_reduction {g q s : ℕ} (hg : 0<g) (hq : 0<q) (hs : s≤q) (h : Prepared ε d (g*q)) :
    ((loss (g*q) g q (height ε (g*q) g) s).card:ℝ) ≤ envelope d (g*q) := by
  have hr := radius_mem h.base.pos hg
  have ht := t_pos h.base.pos hg
  have hz := zpos (g*q)
  have hp := product_pos (g:=g) hq ht
  let n := g*q
  let H := height ε n g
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

theorem fail_reduction {n : ℕ} (h : Prepared ε d n) :
    (Near.failCount n (scrap n) (height ε n):ℝ) ≤ 4*(Z n/(n:ℝ)^d) := by
  have hn := h.base.pos
  have hn1 : (1:ℝ)≤n := by exact_mod_cast hn
  have np : (0:ℝ)<n := by positivity
  have hp := zpos n
  have hl : 0≤envelope d n := by unfold envelope; positivity
  have one (g : ℕ) (hg : g∈n.divisors) :
      (∑ s ∈ range (n/g+1), ((loss n g (n/g) (height ε n g) s).card:ℝ)) ≤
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
      ((loss n g (n/g) (height ε n g) s).card:ℝ)) ≤ (n:ℝ)*(2*n*envelope d n) := by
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


theorem failed (hs : 0<σ)
    (hp : ∀ᶠ n : ℕ in atTop, Prepared ε (reserve σ n) n) :
    ∀ᶠ n : ℕ in atTop, (Near.failCount n (scrap n) (height ε n) : ℝ) ≤
      4 * (Z n * exp (-(σ/2*√n))) := by
  filter_upwards [hp,reserve_bounds hs] with n h hb
  have hn : (0:ℝ)<n := by exact_mod_cast h.base.pos
  have hz := zpos n
  apply (fail_reduction h).trans
  have hpow : (n:ℝ)^(reserve σ n) = exp ((reserve σ n:ℝ)*log n) := by rw [exp_nat_mul, exp_log hn]
  rw [div_eq_mul_inv,hpow]
  -- Rewrite only the reciprocal cost of the polynomial reserve.
  rw [← exp_neg]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (exp_le_exp.mpr (neg_le_neg hb.2)) hz.le) (by norm_num)

theorem subgroup {C : ℝ} (hc : 0≤C) (ih : ∀ n, actual n ≤ C*Z n)
    (hs : σ ≤ c/40) :
    ∀ᶠ n : ℕ in atTop, (n:ℝ)^Deep.exponent n * previous n ≤
      C * (Z n * exp (-(σ*√n))) := by
  filter_upwards [Deep.budget,eventually_ge_atTop (2:ℕ)] with n hb hn
  obtain ⟨j,hj,eq⟩ := exists_mem_eq_sup (range (n/2+1)) (by simp) a
  have hj' := mem_range.mp hj
  rw [previous,eq]
  apply (mul_le_mul_of_nonneg_left (ih j) (by positivity : 0≤(n:ℝ)^Deep.exponent n)).trans
  rw [mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ hc
  have hp := log_nonneg (show (1:ℝ)≤n by exact_mod_cast (show 1≤n by omega))
  have h := Deep.shrink_with_reserve (u:=σ*√n) (d:=0) hn (show j ≤ n/2 by omega) hb
    (by simp only [Nat.cast_zero]; linarith [mul_le_mul_of_nonneg_right hs (sqrt_nonneg (n:ℝ))])
  rw [exp_neg,← div_eq_mul_inv,le_div_iff₀ (exp_pos _),mul_comm]
  simpa using h.le

/-- For every sufficiently small fixed ε, all but exponentially few atoms
have a positive core with deficit below 6⌊ε√n/g⌋ at some divisor g. -/
theorem noCore_exponential (he : admissible ε) :
    ∃ η : ℝ, 0<η ∧
      (fun n => (Majorant.noCore n (Near.K (height ε n)) : ℝ)) =O[atTop]
        (fun n : ℕ => Z n * exp (-(η*√n))) := by
  obtain ⟨σ,hs,hs',hp⟩ := prepared he
  obtain ⟨C,hc,ih⟩ := Deep.global_bound
  refine ⟨σ/2,by positivity,isBigO_iff.mpr ⟨4+C,?_⟩⟩
  have hu := parameters (β:=1/2-3/128) (by norm_num) (by norm_num)
  filter_upwards [hu,Shape.classification,eventually_ge_atTop (2:ℕ),
    failed hs hp,subgroup hc ih hs'] with n hu hshape hn hf hd
  letI : NeZero n := ⟨by omega⟩
  have h := split_count hn (scrap n) (cutoff n) (rounds n) (height ε n)
  rw [no_residual (m:=cutoff n) hn hu.1 (rounds_ok n) hshape,zero_add] at h
  have h' := Nat.cast_le (α:=ℝ) |>.mpr h
  push_cast at h'
  have hz := zpos n
  rw [Real.norm_of_nonneg (by positivity),Real.norm_of_nonneg (by positivity),add_mul]
  exact h'.trans (add_le_add hf hd)

end
end A002956.GeometricSieve
