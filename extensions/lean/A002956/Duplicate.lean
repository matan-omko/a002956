import A002956.Savings

namespace A002956.SieveRates
open Filter Asymptotics Finset Elementary Descent Euler LiftedParts Real
noncomputable section

def excess (g b : ℕ) := exp (b*(c/2*g))

theorem shift_bound {g q : ℕ} (hg : 0<g) (hq : 0<q) (b : ℕ) :
    productAt g q (t (g*q) g) / radius (g*q) g ^ (q+b) ≤ Z (g*q)*excess g b := by
  apply (product_bound hg hq (q+b)).trans
  apply mul_le_mul_of_nonneg_left _ (zpos _).le
  apply exp_le_exp.mpr
  have ht := t_pos (Nat.mul_pos hg hq) hg
  have h1 : (1:ℝ) ≤ ↑(g*q) := by exact_mod_cast Nat.mul_pos hg hq
  have hl : 0 ≤ log (1+2/t (g*q) g) := log_nonneg (le_add_of_nonneg_right (by positivity))
  rw [Nat.cast_add,add_sub_cancel_left]
  apply (sub_le_self _ (by positivity)).trans
  have := c_pos
  exact mul_le_mul_of_nonneg_left (div_le_self (by positivity) (Real.one_le_sqrt.mpr h1))
    (by positivity)

theorem six {n : ℕ} (hn : 0<n) {u : ℝ} (hu : 6*log n ≤ u) :
    exp (-u) ≤ 1/(n:ℝ)^6 := by
  rw [exp_neg,← one_div]
  apply one_div_le_one_div_of_le (by positivity)
  have he := exp_le_exp.mpr hu
  rw [show (6:ℝ)=↑(6:ℕ) by norm_num,exp_nat_mul,exp_log (by positivity)] at he
  exact he

def part (g b n : ℕ) :=
  if g∣n then ((n/g).totient:ℝ) * rowSieve g (n/g) b (4*k n^2) (k n^3) (k n^2)
    (radius n g) else 0

theorem part_bound {g : ℕ} (hg : 0<g) (b : ℕ) :
    part g b =O[atTop] (fun n : ℕ => Z n/(n:ℝ)^4) := by
  let A := ((Nat.card (KernelCode g) * partitions g b : ℕ):ℝ)
  have ha : 0≤A := by unfold A; positivity
  have he : 0<excess g b := exp_pos _
  apply isBigO_iff.mpr
  refine ⟨2*A*excess g b,?_⟩
  filter_upwards [base_small g,deep g hg,eventually_gt_atTop (0:ℕ)] with n hsmall hdeep hn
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
    have hb : B ≤ 1/(n:ℝ)^6 := (missing ht hM hsmall).trans (six hn hdeep.2)
    have hl : L ≤ n*(1/(n:ℝ)^6) := (long ht).trans
      (mul_le_mul_of_nonneg_left (six hn hdeep.1) (Nat.cast_nonneg _))
    have hp : P≤Z n*excess g b := shift_bound hg hq b
    have hv : (q.totient:ℝ)≤n := by
      exact_mod_cast (Nat.totient_le q).trans (Nat.le_mul_of_pos_left q hg)
    have hn1 : (1:ℝ)≤n := by exact_mod_cast hn
    have hn' : (0:ℝ)<n := by linarith
    have hab : B+L ≤ 2*n*(1/(n:ℝ)^6) := by
      linarith [mul_le_mul_of_nonneg_right hn1 (by positivity : 0≤1/(n:ℝ)^6)]
    have hz := zpos n
    rw [part,if_pos (dvd_mul_right g q),Nat.mul_div_cancel_left _ hg,rowSieve,sieveBound,
      mul_div_assoc]
    change ‖(q.totient:ℝ)*(A*((B+L)*P))‖ ≤ 2*A*excess g b*‖Z n/(n:ℝ)^4‖
    rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (by positivity),abs_of_nonneg (by positivity)]
    calc
      _ ≤ (n:ℝ)*(A*((2*n*(1/(n:ℝ)^6))*(Z n*excess g b))) := by gcongr
      _ = _ := by field_simp; ring
  · rw [part,if_neg hd,norm_zero]; positivity

theorem duplicate :
    (fun n => duplicateBound n (4*k n^2) (k n^3) (k n^2) (radius n)) =O[atTop]
      (fun n : ℕ => Z n/(n:ℝ)^4) := by
  have eq (n : ℕ) : duplicateBound n (4*k n^2) (k n^3) (k n^2) (radius n) =
      ∑ g ∈ rows, ∑ b : Fin (maxDefect g+1), part g b.val n := by
    unfold duplicateBound
    rw [sum_coe_sort (Records.divisors n) (fun g => ((n/g).totient:ℝ) *
      ∑ b : Fin (maxDefect g+1), rowSieve g (n/g) b.val (4*k n^2) (k n^3) (k n^2) (radius n g)),
      Records.divisors,sum_filter]
    apply sum_congr rfl
    intro g _
    by_cases h : g∣n <;> simp [part,h,mul_sum]
  simp_rw [eq]
  apply IsBigO.sum
  intro g hg
  exact IsBigO.sum (fun b _ => part_bound (mem_Icc.mp hg).1 b.val)

end
end A002956.SieveRates
