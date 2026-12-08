import A002956.ProfileRowFull

namespace A002956.ProfileRow
open Filter Asymptotics Balance LiftedParts Finset Euler Elementary Descent Real
noncomputable section
variable {g b q : ℕ}

/-- The positive partition may range through q+b. The saddle point
is still evaluated at gq, not at g(q+b). -/
theorem shifted_product (hg : 0<g) (hq : 0<q) (b : ℕ) :
    productAt g (q+b) (t (g*q) g) / radius (g*q) g ^ (q+b) ≤
      Z (g*q)*SieveRates.excess g b := by
  have hn := Nat.mul_pos hg hq
  have ht := t_pos hn hg
  have hd := (radius_mem hn hg).1
  have hp := product_pos (g:=g) (by omega : 0<q+b) ht
  have he : 0<SieveRates.excess g b := exp_pos _
  apply (Real.log_le_log_iff (by positivity) (mul_pos (zpos _) he)).mp
  rw [Real.log_div hp.ne' (by positivity),Real.log_pow,radius,Real.log_exp,
    Real.log_mul (zpos _).ne' he.ne',Z,Real.log_exp,SieveRates.excess,Real.log_exp,Nat.cast_add]
  have h1 : (1:ℝ)≤↑(g*q) := by exact_mod_cast hn
  have hc := c_pos
  have hl : 0 ≤ log (1+2/t (g*q) g) := log_nonneg (le_add_of_nonneg_right (by positivity))
  have hu : t (g*q) g ≤ c/2*g := div_le_self (by positivity) (Real.one_le_sqrt.mpr h1)
  linarith [product_log (g:=g) (by omega : 0<q+b) ht,optimum hg hq,
    mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg b),
    mul_nonneg (Nat.cast_nonneg (α:=ℝ) g) hl]

theorem large_weight (hg : 0<g) (hq : 3≤q) :
    c/6*√↑(g*q) ≤ t (g*q) g * ↑(q/2) := by
  have hq' : 0<q := by omega
  have hn := Nat.mul_pos hg hq'
  have hs : 0<√↑(g*q) := by positivity
  have hc := c_pos
  have h : (q:ℝ)≤3*↑(q/2) := by exact_mod_cast (show q≤3*(q/2) by omega)
  rw [t,div_mul_eq_mul_div _ (√↑(g*q)),le_div_iff₀ hs,mul_assoc,← sq,Real.sq_sqrt (by positivity),Nat.cast_mul]
  convert mul_le_mul_of_nonneg_left h (show 0≤c/6*g by positivity) using 1 <;> ring

theorem list_bound (hg : 0<g) (hq : 3≤q) (hb : b≤q)
    (hl : log (↑(g*q)) ≤ c/36*√↑(g*q)) :
    ((longList g b q).card:ℝ) ≤
      (2*↑(g*q)*(1/(↑(g*q):ℝ)^6))*(Z (g*q)*SieveRates.excess g b) := by
  have hq' : 0<q := by omega
  have hn := Nat.mul_pos hg hq'
  have ht := t_pos hn hg
  obtain ⟨h0,h1⟩ := radius_mem hn hg
  let X := radius (g*q) g
  let L := ∑ i ∈ longTypes (g*(q+b)) (q+b) (q/2), X^size (q+b) i
  have hs := Sieve.large_parts (@size (g*(q+b)) (q+b))
    (fun i => (size_bounds (show 0<q+b by omega) i).1)
    (q+b) (longTypes (g*(q+b)) (q+b) (q/2)) h0 h1
  have hs' : ((longList g b q).card:ℝ) ≤ L*(productAt g (q+b) (t (g*q) g) / X^(q+b)) := by
    rw [← mul_div_assoc,le_div_iff₀ (pow_pos h0 _)]
    exact hs
  have hl' : L ≤ 2*↑(g*q)*(1/(↑(g*q):ℝ)^6) := by
    apply (SieveRates.long ht).trans
    apply mul_le_mul _ (SieveRates.six hn (by linarith [large_weight hg hq])) (by positivity)
      (by positivity)
    exact_mod_cast (show g*(q+b)≤2*(g*q) by nlinarith)
  apply hs'.trans
  exact mul_le_mul hl' (shifted_product hg hq' b)
    (div_pos (product_pos (by omega) ht) (pow_pos h0 _)).le (by positivity)

def term (g b n : ℕ) :=
  if g∣n then ((n/g).totient:ℝ)/g * ((freeCount g b (n/g):ℝ)-count g b (n/g)) else 0

theorem term_rate (hg : 0<g) (b : ℕ) :
    term g b =O[atTop] (fun n : ℕ => Z n/(n:ℝ)^4) := by
  let A : ℝ := Nat.card (Ledger g b)
  have ha : 0≤A := Nat.cast_nonneg _
  have hx : 0<SieveRates.excess g b := exp_pos _
  have hc := c_pos
  apply isBigO_iff.mpr
  refine ⟨2*A*SieveRates.excess g b,?_⟩
  filter_upwards [SieveRates.log_gap (by norm_num : (0:ℝ)<1/2) (show 0<c/36 by positivity),
    eventually_ge_atTop (g*(3+b))] with n hl hn
  rw [← sqrt_eq_rpow] at hl
  by_cases hd : g∣n
  · obtain ⟨q,rfl⟩ := hd
    have hq := Nat.le_of_mul_le_mul_left hn hg
    have hp : 0<q := by omega
    have hn' := Nat.mul_pos hg hp
    have hz := zpos (g*q)
    obtain ⟨h0,h1⟩ := tail_card hg hp b
    have hh : |(freeCount g b q:ℝ)-count g b q| ≤ A*(longList g b q).card := by
      rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast h0)),sub_le_iff_le_add']
      unfold A
      exact_mod_cast h1
    have hv : (q.totient:ℝ)/g≤↑(g*q) := by
      apply (div_le_self (by positivity) (by exact_mod_cast hg : (1:ℝ)≤g)).trans
      exact_mod_cast (Nat.totient_le q).trans (Nat.le_mul_of_pos_left q hg)
    have he := list_bound hg (show 3≤q by omega) (show b≤q by omega) hl
    rw [term,if_pos (dvd_mul_right g q),Nat.mul_div_cancel_left _ hg,Real.norm_eq_abs,
      abs_mul,abs_of_nonneg (by positivity : 0≤(q.totient:ℝ)/g),Real.norm_eq_abs,
      abs_of_nonneg (by positivity : 0≤Z (g*q)/(↑(g*q):ℝ)^4)]
    apply (mul_le_mul hv (hh.trans (mul_le_mul_of_nonneg_left he ha)) (abs_nonneg _) (by positivity)).trans_eq
    field_simp
    ring
  · simp only [term,if_neg hd,norm_zero]
    positivity

end
end A002956.ProfileRow
