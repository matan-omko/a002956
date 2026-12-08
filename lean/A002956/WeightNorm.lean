import A002956.PowerPeriod
import Mathlib.NumberTheory.ArithmeticFunction
import Mathlib.Data.Nat.Factorization.Induction

/-! # The norm of the functional extracting a divisor weight

Multiplying the observed sum by φ turns it into a Dirichlet convolution.
The inverse kernel and its absolute value are evaluated together on prime powers.
-/

namespace A002956.Power
open Finset ArithmeticFunction
noncomputable section

private def phiAF : ArithmeticFunction ℝ :=
  ⟨fun n => n.totient, by simp⟩

private theorem phiAF_mult : IsMultiplicative phiAF := by
  refine ⟨by simp [phiAF], fun {m n} h => ?_⟩
  change ((m*n).totient : ℝ) = (m.totient : ℝ) * n.totient
  rw [Nat.totient_mul h, Nat.cast_mul]

private theorem conv (a b : ArithmeticFunction ℝ) (m : ℕ) :
    (a * b) m = ∑ d ∈ m.divisors, a d * b (m / d) := by
  rw [ArithmeticFunction.mul_apply, Nat.sum_divisorsAntidiagonal (fun d q => a d * b q)]

private theorem prime_conv (t : ℕ → ℝ) {p : ℕ} (hp : p.Prime) (k : ℕ) :
    (phiAF * prodPrimeFactors t) (p^(k+1)) =
      (p:ℝ)^k * (t p + (p:ℝ) - 1) := by
  have ht : (∑ i ∈ range (k+1), phiAF (p^i)) = (p:ℝ)^k := by
    have h := Nat.sum_totient (p^k)
    rw [Nat.sum_divisors_prime_pow hp] at h
    change (∑ i ∈ range (k+1), ((p^i).totient : ℝ)) = (p:ℝ)^k
    exact_mod_cast h
  rw [conv, Nat.sum_divisors_prime_pow hp, sum_range_succ]
  have hs : (∑ i ∈ range (k+1), phiAF (p^i) * prodPrimeFactors t (p^(k+1)/p^i)) =
      (p:ℝ)^k * t p := by
    rw [← ht, sum_mul]
    apply sum_congr rfl
    intro i hi
    have hl := mem_range.mp hi
    rw [Nat.pow_div hl.le hp.pos, prodPrimeFactors_apply (pow_ne_zero _ hp.ne_zero),
      Nat.primeFactors_prime_pow (by omega) hp, prod_singleton]
  rw [hs, Nat.div_self (pow_pos hp.pos _), (IsMultiplicative.prodPrimeFactors t).map_one,
    mul_one]
  change _ + ((p^(k+1)).totient : ℝ) = _
  rw [Nat.totient_prime_pow_succ hp, Nat.cast_mul, Nat.cast_pow, Nat.cast_sub hp.one_le,
    Nat.cast_one]
  ring

private def invPhi : ArithmeticFunction ℝ := prodPrimeFactors (fun p => 1-(p:ℝ))
private def absInv : ArithmeticFunction ℝ := prodPrimeFactors (fun p => |1-(p:ℝ)|)

private theorem inverse : phiAF * invPhi = 1 := by
  apply (IsMultiplicative.eq_iff_eq_on_prime_powers _
    (phiAF_mult.mul (IsMultiplicative.prodPrimeFactors _)) _ isMultiplicative_one).2
  intro p i hp
  cases i with
  | zero =>
    rw [pow_zero, (phiAF_mult.mul (IsMultiplicative.prodPrimeFactors _)).map_one,
      isMultiplicative_one.map_one]
  | succ k =>
    rw [prime_conv _ hp k, one_apply_ne (ne_of_gt (one_lt_pow₀ hp.one_lt (Nat.succ_ne_zero k)))]
    ring

private theorem norm_conv {m : ℕ} (hm : 0 < m) :
    (phiAF * absInv) m = (2:ℝ)^m.primeFactors.card * m.totient := by
  let twos : ArithmeticFunction ℝ := prodPrimeFactors (fun _ => (2:ℝ))
  have mult : IsMultiplicative twos := IsMultiplicative.prodPrimeFactors _
  have he : phiAF * absInv = twos.pmul phiAF := by
    apply (IsMultiplicative.eq_iff_eq_on_prime_powers _
      (phiAF_mult.mul (IsMultiplicative.prodPrimeFactors _)) _ (mult.pmul phiAF_mult)).2
    intro p i hp
    cases i with
    | zero =>
      rw [pow_zero, (phiAF_mult.mul (IsMultiplicative.prodPrimeFactors _)).map_one,
        (mult.pmul phiAF_mult).map_one]
    | succ k =>
      have h : (1:ℝ) ≤ p := by exact_mod_cast hp.one_le
      rw [prime_conv _ hp k, pmul_apply]
      change _ = prodPrimeFactors (fun _ => (2:ℝ)) (p^(k+1)) * ((p^(k+1)).totient:ℝ)
      rw [prodPrimeFactors_apply (pow_ne_zero _ hp.ne_zero),
        Nat.primeFactors_prime_pow (Nat.succ_ne_zero k) hp, prod_singleton,
        abs_of_nonpos (sub_nonpos.mpr h), Nat.totient_prime_pow_succ hp,
        Nat.cast_mul, Nat.cast_pow, Nat.cast_sub hp.one_le, Nat.cast_one]
      ring
  rw [he, pmul_apply]
  simp [twos, prodPrimeFactors_apply hm.ne', phiAF]

private theorem conv_weights {m n : ℕ} (hn : 0 < n) (hle : n ≤ m)
    (u : ArithmeticFunction ℝ) :
    (u * phiAF) n = (∑ g ∈ Icc 1 m, u g * w g n) * (n.totient:ℝ) := by
  have ht : (0:ℝ) < n.totient := by exact_mod_cast Nat.totient_pos.mpr hn
  have hsub : n.divisors ⊆ Icc 1 m := by
    intro i hi
    exact mem_Icc.mpr ⟨Nat.pos_of_mem_divisors hi,
      (Nat.le_of_dvd hn (Nat.mem_divisors.mp hi).1).trans hle⟩
  rw [conv, ← sum_subset hsub (f := fun g => u g * w g n)
    (fun g _ hg => by dsimp only; rw [w_of_not_dvd (fun hd => hg (Nat.mem_divisors.mpr ⟨hd,hn.ne'⟩)), mul_zero]),
    sum_mul]
  apply sum_congr rfl
  intro g hg
  rw [w_pos_arg g hn, if_pos (Nat.mem_divisors.mp hg).1, mul_assoc, div_mul_cancel₀ _ ht.ne']
  rfl

/-- Recover each coefficient by a finite sum of values on divisors of its index. -/
theorem dual_extract {m L : ℕ} (hm : 0 < m) (hle : m ≤ L) (v : ℕ → ℝ) :
    v m = ∑ d ∈ m.divisors, (∑ g ∈ Icc 1 L, v g * w g d) * (d.totient:ℝ) *
      ∏ p ∈ (m / d).primeFactors, (1-(p:ℝ)) := by
  let u : ArithmeticFunction ℝ := ⟨fun g => if g = 0 then 0 else v g, by simp⟩
  have hv : v m = ((u * phiAF) * invPhi) m := by
    rw [mul_assoc, inverse, mul_one]
    simp [u,hm.ne']
  rw [hv, conv]
  apply sum_congr rfl
  intro d hd
  have hd' := Nat.pos_of_mem_divisors hd
  have hdle := Nat.le_of_dvd hm (Nat.mem_divisors.mp hd).1
  have hpos := Nat.div_pos hdle hd'
  rw [conv_weights hd' (hdle.trans hle), invPhi, prodPrimeFactors_apply hpos.ne']
  congr 2
  apply sum_congr rfl
  intro g hg
  have hg' : 0 < g := (mem_Icc.mp hg).1
  simp [u,hg'.ne']

/-- A divisor of m witnesses the lower bound for the supremum norm. -/
theorem dual_bound {m : ℕ} (hm : 0<m) (v : ℕ → ℝ) :
    ∃ n : ℕ, 0 < n ∧ |v m| / ((2:ℝ)^m.primeFactors.card * (m.totient:ℝ)) ≤
      |∑ g ∈ Finset.Icc 1 m, v g * w g n| := by
  let F := fun n => ∑ g ∈ Icc 1 m, v g * w g n
  obtain ⟨n,hn,hmax⟩ := exists_max_image m.divisors (fun d => |F d|)
    ⟨m,Nat.mem_divisors.mpr ⟨dvd_rfl,hm.ne'⟩⟩
  have ht : (0:ℝ) < m.totient := by exact_mod_cast Nat.totient_pos.mpr hm
  refine ⟨n,Nat.pos_of_mem_divisors hn,(div_le_iff₀ (by positivity)).2 ?_⟩
  change |v m| ≤ |F n| * _
  rw [dual_extract hm le_rfl v, ← norm_conv hm, conv, mul_sum]
  apply (abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum
  intro d hd
  have hpos := Nat.div_pos (Nat.le_of_dvd hm (Nat.mem_divisors.mp hd).1)
    (Nat.pos_of_mem_divisors hd)
  rw [abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg d.totient : (0:ℝ) ≤ d.totient),
    abs_prod, absInv, prodPrimeFactors_apply hpos.ne', mul_assoc]
  exact mul_le_mul_of_nonneg_right (hmax d hd) (mul_nonneg (Nat.cast_nonneg _)
    (prod_nonneg fun _ _ => abs_nonneg _))

end
end A002956.Power

namespace A002956.Power
open Finset
noncomputable section

/-- The weight of a product of coprime indices factors pointwise. -/
theorem w_coprime_mul {g h : ℕ} (hg : 0 < g) (hh : 0 < h) (hc : g.Coprime h)
    (n : ℕ) : w (g*h) n = w g n * w h n := by
  by_cases hd : g*h ∣ n
  · obtain ⟨q,rfl⟩ := hd
    have h₁ : w g (g*h*q) = w g (g*(q*h)) := by congr 1; ring
    have h₂ : w h (g*h*q) = w h (h*(q*g)) := by congr 1; ring
    have hf : (g*h).gcd q = (g.gcd q)*(h.gcd q) := by
      rw [Nat.gcd_comm, hc.gcd_mul, Nat.gcd_comm q g, Nat.gcd_comm q h]
    have hcop := Nat.Coprime.of_dvd_left (Nat.gcd_dvd_left g q)
      (Nat.Coprime.of_dvd_right (Nat.gcd_dvd_left h q) hc)
    rw [h₁,h₂,w_mul (Nat.mul_pos hg hh),w_mul hg,w_mul hh,
      hc.symm.gcd_mul_right_cancel_right, hc.gcd_mul_right_cancel_right,
      hf, Nat.totient_mul hcop, Nat.totient_mul hc]
    push_cast
    rw [div_mul_div_comm]
    congr 1
    ring
  · rw [w_of_not_dvd hd]
    by_cases h₁ : g ∣ n
    · rw [w_of_not_dvd (show ¬h ∣ n from fun h₂ => hd (hc.mul_dvd_of_dvd_of_dvd h₁ h₂)), mul_zero]
    · rw [w_of_not_dvd h₁,zero_mul]

private theorem centered_weight {q : ℕ} (hq : 0 < q) (n : ℕ) :
    |w q n - 1 / (2 * (q.totient:ℝ))| ≤ 1 / (2 * (q.totient:ℝ)) := by
  have hi : w q n ≤ 1 / (q.totient:ℝ) := by
    by_cases hd : q ∣ n
    · obtain ⟨k,rfl⟩ := hd
      have ht : 0 < (q.totient:ℝ) := by exact_mod_cast Nat.totient_pos.mpr hq
      have hd : 0 < q.gcd k := Nat.gcd_pos_of_pos_left k hq
      rw [w_mul hq, div_le_div_iff₀ (by positivity) ht,one_mul,mul_comm]
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.totient_le _) ht.le
    · rw [w_of_not_dvd hd]; positivity
  rw [abs_le]
  have ht : 1 / (q.totient:ℝ) = 2 * (1 / (2 * (q.totient:ℝ))) := by ring
  rw [ht] at hi
  constructor <;> linarith [w_nonneg q n]

/-- Expand the product of the centered weights of the exact prime powers
in m. Each factor costs 1 / (2 φ(q)), and the leading coefficient is one. -/
private theorem centered_product {m : ℕ} (hm : 0 < m) :
    ∃ v : ℕ → ℝ, v m = 1 ∧ ∀ n : ℕ,
      |∑ g ∈ m.divisors, v g * w g n| ≤
        1 / ((2:ℝ)^m.primeFactors.card * (m.totient:ℝ)) := by
  induction m using Nat.recOnPrimePow with
  | h0 => omega
  | h1 => exact ⟨fun _ => 1, rfl, fun n => by simp [w_one]⟩
  | h a p e hp hpa he ih =>
    let q := p^e
    have hq : 1 < q := Nat.one_lt_pow he.ne' hp.one_lt
    have hqp : 0 < q := by omega
    have ha : 0 < a := Nat.pos_of_ne_zero fun h => hpa (h ▸ dvd_zero p)
    have hc : q.Coprime a := (hp.coprime_iff_not_dvd.mpr hpa).pow_left _
    have hm' := Nat.mul_pos hqp ha
    have ht : q.primeFactors.card = 1 := by
      simp [q, Nat.primeFactors_pow p he.ne', hp]
    obtain ⟨v,hv,hi⟩ := ih ha
    let c := 1 / (2 * (q.totient:ℝ))
    let u := fun g => ∑ d ∈ a.divisors,
      ((if g = q*d then v d else 0) - (if g = d then c * v d else 0))
    change ∃ u : ℕ → ℝ, u (q*a) = 1 ∧ ∀ n : ℕ,
      |∑ g ∈ (q*a).divisors, u g * w g n| ≤
        1 / ((2:ℝ)^(q*a).primeFactors.card * ((q*a).totient:ℝ))
    refine ⟨u,?_,?_⟩
    · have hlt : a < q*a := by simpa using Nat.mul_lt_mul_of_pos_right hq ha
      have hnot : q*a ∉ a.divisors := fun hd =>
        not_le.mpr hlt (Nat.le_of_dvd ha (Nat.mem_divisors.mp hd).1)
      simp only [u, sum_sub_distrib, Nat.mul_right_inj hqp.ne',
        sum_ite_eq, hnot, Nat.mem_divisors_self a ha.ne', if_true, if_false, hv, sub_zero]
    intro n
    have hu : (∑ g ∈ (q*a).divisors, u g * w g n) =
        (w q n - c) * (∑ d ∈ a.divisors, v d * w d n) := by
      simp only [u, sum_mul]
      rw [sum_comm, mul_sum]
      apply sum_congr rfl
      intro d hd
      have hd' := (Nat.mem_divisors.mp hd).1
      have h₁ : q*d ∈ (q*a).divisors :=
        Nat.mem_divisors.mpr ⟨mul_dvd_mul_left q hd',hm'.ne'⟩
      have h₂ : d ∈ (q*a).divisors :=
        Nat.mem_divisors.mpr ⟨dvd_mul_of_dvd_right hd' q,hm'.ne'⟩
      simp only [sub_mul, ite_mul, zero_mul, sum_sub_distrib, sum_ite_eq', if_pos h₁, if_pos h₂,
        w_coprime_mul hqp (Nat.pos_of_mem_divisors hd) (Nat.Coprime.of_dvd_right hd' hc)]
      ring
    rw [hu, abs_mul, Nat.primeFactors_mul hqp.ne' ha.ne', card_union_of_disjoint
      hc.disjoint_primeFactors,ht,pow_add,pow_one,Nat.totient_mul hc,Nat.cast_mul]
    refine (mul_le_mul (centered_weight hqp n) (hi n) (abs_nonneg _) (by positivity)).trans ?_
    rw [div_mul_div_comm, one_mul]
    exact le_of_eq (by congr 1; ring)

/-- An extremal combination supported on the divisors of m, with coefficient
one on the last weight. Its norm attains the universal dual lower bound. -/
theorem primal_bound {m : ℕ} (hm : 0 < m) :
    ∃ v : ℕ → ℝ, v m = 1 ∧ ∀ n : ℕ, 0 < n →
      |∑ g ∈ Icc 1 m, v g * w g n| ≤ 1 / ((2:ℝ)^m.primeFactors.card * (m.totient:ℝ)) := by
  obtain ⟨v,hv,hi⟩ := centered_product hm
  refine ⟨fun g => if g ∈ m.divisors then v g else 0,
    by simpa [Nat.mem_divisors_self m hm.ne'] using hv, ?_⟩
  intro n _
  have hs : m.divisors ⊆ Icc 1 m := fun g hg => mem_Icc.mpr
    ⟨Nat.pos_of_mem_divisors hg, Nat.le_of_dvd hm (Nat.mem_divisors.mp hg).1⟩
  rw [← sum_subset hs (fun g _ hg => by simp only [if_neg hg,zero_mul])]
  simpa only [show (∑ g ∈ m.divisors, (if g ∈ m.divisors then v g else 0) * w g n) =
    ∑ g ∈ m.divisors, v g * w g n from sum_congr rfl fun g hg => by rw [if_pos hg]] using hi n

end
end A002956.Power
