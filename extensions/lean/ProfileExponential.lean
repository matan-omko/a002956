import FullTail
import ProfileEstimate
import A002956.ProfileRowTail

namespace A002956.GeometricSieve
open Filter Asymptotics Balance LiftedParts Finset Euler Elementary Descent Real ProfileRow SieveRates
noncomputable section
variable {g b q : ℕ}

private theorem tilted_product (hg : 0<g) (hq : 0<q) (b : ℕ) :
    productAt g (q+b) (t (g*q) g) / radius (g*q) g ^ (q+b) ≤
      Z (g*q)*exp ((b:ℝ)*t (g*q) g) := by
  have hn := Nat.mul_pos hg hq
  have ht := t_pos hn hg
  have hd := (radius_mem hn hg).1
  have hp := product_pos (g:=g) (by omega : 0<q+b) ht
  have he : 0<exp ((b:ℝ)*t (g*q) g) := exp_pos _
  apply (Real.log_le_log_iff (by positivity) (mul_pos (zpos _) he)).mp
  rw [Real.log_div hp.ne' (by positivity),Real.log_pow,radius,Real.log_exp,
    Real.log_mul (zpos _).ne' he.ne',Z,Real.log_exp,Real.log_exp,Nat.cast_add]
  have hl : 0 ≤ log (1+2/t (g*q) g) := log_nonneg (le_add_of_nonneg_right (by positivity))
  linarith [product_log (g:=g) (by omega : 0<q+b) ht,optimum hg hq,
    mul_nonneg (Nat.cast_nonneg (α:=ℝ) g) hl]

private theorem tilted_long (hg : 0<g) (hq : 3≤q) (hb : b≤q) :
    ((longList g b q).card : ℝ) ≤
      (2*(g:ℝ)*q*exp (-(c/6*√↑(g*q))))*(Z (g*q)*exp ((b:ℝ)*t (g*q) g)) := by
  have hq' : 0<q := by omega
  have hn := Nat.mul_pos hg hq'
  have ht := t_pos hn hg
  obtain ⟨h0,h1⟩ := radius_mem hn hg
  let r := radius (g*q) g
  let L := ∑ i ∈ longTypes (g*(q+b)) (q+b) (q/2), r^size (q+b) i
  have hs := Sieve.large_parts (@size (g*(q+b)) (q+b))
    (fun i => (size_bounds (show 0<q+b by omega) i).1)
    (q+b) (longTypes (g*(q+b)) (q+b) (q/2)) h0 h1
  have hs' : ((longList g b q).card:ℝ) ≤ L*(productAt g (q+b) (t (g*q) g) / r^(q+b)) := by
    rw [← mul_div_assoc,le_div_iff₀ (pow_pos h0 _)]
    exact hs
  have hl : L ≤ 2*(g:ℝ)*q*exp (-(c/6*√↑(g*q))) := by
    apply (SieveRates.long ht).trans
    refine mul_le_mul ?_ (exp_le_exp.mpr (neg_le_neg ?_)) (by positivity) (by positivity)
    · exact_mod_cast (show g*(q+b)≤2*g*q by nlinarith)
    · exact large_weight hg hq
  apply hs'.trans
  exact mul_le_mul hl (tilted_product hg hq' b)
    (div_pos (product_pos (by omega) ht) (pow_pos h0 _)).le (by positivity)


theorem profile_exponential :
    ∃ δ σ : ℝ, 0<δ ∧ 0<σ ∧ ∀ᶠ n : ℕ in atTop, ∀ g q b : ℕ, 0<g → n=g*q →
      (g:ℝ)*(1+b) ≤ δ*√n →
      |(freeCount g b q:ℝ)-(ProfileRow.count g b q:ℝ)| ≤
        (1+n:ℝ)*Z n*exp (-(σ*√n)) := by
  have hc := c_pos
  let δ := c/96
  have hd : 0<δ := by unfold δ; positivity
  refine ⟨δ,c/12,hd,by positivity,?_⟩
  filter_upwards [profile_estimate hd, power_gap (by norm_num : (1/2:ℝ)<1) (3*δ),
    large_power (by norm_num : (0:ℝ)<1/2) (log 2 / (c/24))]
    with n hp hw he
  intro g q b hg hq hwid
  subst n
  rw [← sqrt_eq_rpow,rpow_one] at hw
  rw [← sqrt_eq_rpow,div_le_iff₀ (by positivity)] at he
  have he' : (2:ℝ) ≤ exp (c/24*√↑(g*q)) := by
    rw [← Real.log_le_iff_le_exp (by norm_num)]
    linarith
  have hroom : 3*(1+b) ≤ q := by
    apply Nat.le_of_mul_le_mul_left _ hg
    have : (g:ℝ)*(3*(1+b)) ≤ ↑(g*q) := by linarith
    exact_mod_cast this
  have room : 2*b<q := by omega
  obtain ⟨h0,h1⟩ := full_tail_card hg room
  have ht : |(freeCount g b q:ℝ)-ProfileRow.count g b q| ≤
      (Nat.card (Profile g b):ℝ)*(longList g b q).card := by
    rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast h0)),sub_le_iff_le_add']
    exact_mod_cast h1
  have hz := zpos (g*q)
  refine (ht.trans (mul_le_mul_of_nonneg_left (tilted_long (b:=b) hg (by omega) (by omega))
    (Nat.cast_nonneg _))).trans ?_
  calc
    _ = ((↑(g*q):ℝ)*Z (g*q)) *
        (2*((Nat.card (Profile g b):ℝ) * exp ((b:ℝ)*t (g*q) g)) *
          exp (-(c/6*√↑(g*q)))) := by rw [Nat.cast_mul]; ring
    _ ≤ ((1+↑(g*q):ℝ)*Z (g*q)) *
        (exp (c/24*√↑(g*q))*exp (4*δ*√↑(g*q))*exp (-(c/6*√↑(g*q)))) := by
      have hh := hp g b hg hwid
      gcongr
      linarith
    _ = _ := by
      rw [← exp_add,← exp_add]
      unfold δ
      ring_nf

end
end A002956.GeometricSieve
