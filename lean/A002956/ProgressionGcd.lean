import A002956.Progression
import A002956.DeepSharp
import Mathlib.NumberTheory.ArithmeticFunction

namespace A002956.Power
open Finset
noncomputable section

def modulus (K : ℕ) := (Icc 1 (K+1)).lcm (fun g => g*rad g)

theorem modulus_pos (K : ℕ) : 0 < modulus K := by
  simpa [visiblePeriod,modulus] using visiblePeriod_pos K 0 0

private theorem prime_power_lcm {s : Finset ℕ} {f : ℕ → ℕ} (hs : ∀ g ∈ s, 0 < f g)
    {p k : ℕ} (hp : p.Prime) (hd : p^(k+1) ∣ s.lcm f) :
    ∃ g ∈ s, p^(k+1) ∣ f g := by
  induction s using Finset.induction_on with
  | empty =>
    rw [lcm_empty] at hd
    exact (hp.not_dvd_one ((dvd_pow_self p (Nat.succ_ne_zero k)).trans hd)).elim
  | @insert a s ha ih =>
    have ha' := hs a (mem_insert_self _ _)
    have hs' (g : ℕ) (h : g∈s) := hs g (mem_insert_of_mem h)
    have hu : s.lcm f ≠ 0 := by
      intro h
      obtain ⟨i,hi,he⟩ := Finset.lcm_eq_zero_iff.mp h
      exact (hs' i hi).ne' he
    rw [lcm_insert] at hd
    change p^(k+1) ∣ (f a).lcm (s.lcm f) at hd
    rw [hp.pow_dvd_iff_le_factorization (Nat.lcm_ne_zero ha'.ne' hu),
      Nat.factorization_lcm ha'.ne' hu,Finsupp.sup_apply,le_sup_iff] at hd
    rcases hd with hd|hd
    · exact ⟨a,mem_insert_self _ _,(hp.pow_dvd_iff_le_factorization ha'.ne').mpr hd⟩
    · obtain ⟨g,hg,hd'⟩ := ih hs' ((hp.pow_dvd_iff_le_factorization hu).mpr hd)
      exact ⟨g,mem_insert_of_mem hg,hd'⟩

private theorem strip_rad {g p k : ℕ} (gp : 0<g) (hp : p.Prime)
    (hd : p^(k+1) ∣ g*rad g) : p∣g ∧ p^k∣g := by
  have hdg : p∣g :=
    (hp.dvd_mul.mp ((dvd_pow_self p (Nat.succ_ne_zero k)).trans hd)).elim id
      (fun hh => hh.trans (rad_dvd g))
  have hr : (rad g).factorization p = 1 := by
    unfold rad
    rw [Nat.factorization_prod (fun x hx => (Nat.prime_of_mem_primeFactors hx).ne_zero),
      Finsupp.finset_sum_apply,sum_eq_single_of_mem p (Nat.mem_primeFactors.mpr ⟨hp,hdg,gp.ne'⟩)]
    · simp [hp.factorization]
    · intro q hq hn; simp [(Nat.prime_of_mem_primeFactors hq).factorization,hn]
  rw [hp.pow_dvd_iff_le_factorization (Nat.mul_pos gp (rad_pos g)).ne',
    Nat.factorization_mul gp.ne' (rad_pos g).ne',Finsupp.add_apply,hr] at hd
  have hk := (hp.pow_dvd_iff_le_factorization gp.ne').mpr (Nat.le_of_succ_le_succ hd)
  exact ⟨hdg,hk⟩

/-- The common modulus contains exactly one extra p-factor beyond the
largest power of p not exceeding K+1, for each p at most K+1. -/
theorem pow_dvd_modulus_iff (K : ℕ) {p : ℕ} (hp : p.Prime) (k : ℕ) :
    p^(k+1) ∣ modulus K ↔ p ≤ K+1 ∧ p^k ≤ K+1 := by
  constructor
  · intro h
    obtain ⟨g,hg,hd⟩ := prime_power_lcm (s:=Icc 1 (K+1)) (f:=fun g => g*rad g)
      (fun g h => Nat.mul_pos (mem_Icc.mp h).1 (rad_pos g)) hp h
    have gp : 0<g := (mem_Icc.mp hg).1
    obtain ⟨hdg,hk⟩ := strip_rad gp hp hd
    exact ⟨(Nat.le_of_dvd gp hdg).trans (mem_Icc.mp hg).2,
      (Nat.le_of_dvd gp hk).trans (mem_Icc.mp hg).2⟩
  · rintro ⟨hl,hu⟩
    by_cases hk : k=0
    · subst k
      rw [pow_one]
      exact (dvd_mul_right p (rad p)).trans (Finset.dvd_lcm (f:=fun g => g*rad g)
        (mem_Icc.mpr ⟨hp.pos,hl⟩))
    · have h := Finset.dvd_lcm (s:=Icc 1 (K+1)) (f:=fun g => g*rad g) (b:=p^k)
        (mem_Icc.mpr ⟨pow_pos hp.pos _,hu⟩)
      simpa [modulus,rad,Nat.primeFactors_prime_pow hk hp,pow_succ] using h

/-- The simultaneous modulus is the ordinary lcm times its squarefree kernel. -/
theorem modulus_eq (K : ℕ) : modulus K =
    (Icc 1 (K+1)).lcm id * rad ((Icc 1 (K+1)).lcm id) := by
  let L := (Icc 1 (K+1)).lcm id
  have hl : 0<L := by
    apply Nat.pos_of_ne_zero
    intro h
    obtain ⟨i,hi,he⟩ := Finset.lcm_eq_zero_iff.mp h
    exact (show 0 < i from (mem_Icc.mp hi).1).ne' he
  apply Nat.dvd_antisymm
  · apply Finset.lcm_dvd
    intro g hg
    have hd : g∣L := Finset.dvd_lcm (f:=id) hg
    exact mul_dvd_mul hd (prod_dvd_prod_of_subset _ _ (fun x => x)
      (Nat.primeFactors_mono hd hl.ne'))
  · apply (Nat.dvd_iff_prime_pow_dvd_dvd _ _).mpr
    intro p k hp hd
    obtain _|k := k
    · simp
    have hbound (j : ℕ) (hj : p^j∣L) : p^j ≤ K+1 := by
      obtain _|j := j
      · simp
      obtain ⟨g,hg,hp'⟩ := prime_power_lcm (s:=Icc 1 (K+1)) (f:=id)
        (fun _ h => (mem_Icc.mp h).1) hp hj
      exact (Nat.le_of_dvd (mem_Icc.mp hg).1 hp').trans (mem_Icc.mp hg).2
    obtain ⟨h₁,h₂⟩ := strip_rad hl hp hd
    exact (pow_dvd_modulus_iff K hp k).mpr ⟨by simpa using hbound 1 (by simpa using h₁),
      hbound k h₂⟩

private theorem prefix_gcd_dvd {K n m : ℕ}
    (h : ∀ g ∈ Icc 1 (K+1), w g n = w g m) : n.gcd (modulus K) ∣ m := by
  apply (Nat.dvd_iff_prime_pow_dvd_dvd _ _).mpr
  intro p k hp hd
  obtain _|k := k
  · simp
  obtain ⟨hn,hm⟩ := Nat.dvd_gcd_iff.mp hd
  obtain ⟨hl,hu⟩ := (pow_dvd_modulus_iff K hp k).mp hm
  by_cases hk : k=0
  · subst k
    rw [pow_one] at hn ⊢
    rw [← w_ne_zero_iff_dvd hp.pos,← h p (mem_Icc.mpr ⟨hp.pos,hl⟩)]
    exact (w_ne_zero_iff_dvd hp.pos n).mpr hn
  · rw [← w_prime_power hp (Nat.pos_of_ne_zero hk),← h (p^k) (mem_Icc.mpr ⟨pow_pos hp.pos _,hu⟩)]
    exact (w_prime_power hp (Nat.pos_of_ne_zero hk) _).mpr hn

variable {a : ℕ → ℕ → ℝ}

/-- Two arguments give exactly the same prefix if and only if they have the
same gcd with the least common period. -/
theorem Local.prefix_gcd_iff (ha : Local a) (K n m : ℕ) :
    (∀ k ≤ K, C a k n = C a k m) ↔ n.gcd (modulus K) = m.gcd (modulus K) := by
  rw [ha.prefix_eq_iff]
  constructor
  · intro h
    exact Nat.dvd_antisymm (Nat.dvd_gcd (prefix_gcd_dvd h) (Nat.gcd_dvd_right _ _))
      (Nat.dvd_gcd (prefix_gcd_dvd (fun g hg => (h g hg).symm)) (Nat.gcd_dvd_right _ _))
  · intro h g hg
    have hd : g*rad g ∣ modulus K := Finset.dvd_lcm (f:=fun g => g*rad g) hg
    have gp : 0<g := (mem_Icc.mp hg).1
    rw [← w_gcd gp hd n,← w_gcd gp hd m,h]

def vector (a : ℕ → ℕ → ℝ) (K n : ℕ) (k : Fin (K+1)) := C a k.val n

theorem Local.vector_eq_iff (ha : Local a) (K n m : ℕ) :
    vector a K n = vector a K m ↔ n.gcd (modulus K) = m.gcd (modulus K) := by
  rw [← ha.prefix_gcd_iff]
  exact ⟨fun h k hk => congrFun h ⟨k,Nat.lt_succ_of_le hk⟩,
    fun h => funext fun i => h i.val (Nat.le_of_lt_succ i.isLt)⟩

theorem Local.prefix_count (ha : Local a) (K : ℕ) :
    (Set.range (vector a K)).ncard = (modulus K).divisors.card := by
  rw [← Set.ncard_coe_Finset]
  symm
  apply Set.ncard_congr (fun n _ => vector a K n) (fun n _ => Set.mem_range_self n)
  · intro n m hn hm he
    have e := (ha.vector_eq_iff K n m).mp he
    rw [Nat.gcd_eq_left (Nat.mem_divisors.mp hn).1,Nat.gcd_eq_left (Nat.mem_divisors.mp hm).1] at e
    exact e
  · rintro _ ⟨n,rfl⟩
    refine ⟨n.gcd (modulus K),Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right _ _,(modulus_pos K).ne'⟩,?_⟩
    exact (ha.vector_eq_iff K _ _).mpr (Nat.gcd_eq_left (Nat.gcd_dvd_right _ _))

end
end A002956.Power

namespace A002956.Power

/-- The four independent prime valuations have respectively 5, 4, 3
and 3 possible truncated values. -/
theorem nine_divisor_count : (529200:ℕ).divisors.card = 180 := by
  rw [show (529200:ℕ) = 16 * (27 * (25 * 49)) by decide,
    Nat.Coprime.card_divisors_mul (by decide : Nat.Coprime 16 (27 * (25 * 49))),
    Nat.Coprime.card_divisors_mul (by decide : Nat.Coprime 27 (25 * 49)),
    Nat.Coprime.card_divisors_mul (by decide : Nat.Coprime 25 49)]
  decide +kernel

variable {a : ℕ → ℕ → ℝ} {K : ℕ}

theorem Local.nine_modulus (ha : Local a) (hk : K=8 ∨ K=9) :
    modulus K = 529200 := by
  apply Nat.dvd_antisymm
  · exact (ha.common_period_iff K _).mp ((ha.nine_period hk _).mpr (dvd_refl _))
  · exact (ha.nine_period hk _).mp ((ha.common_period_iff K _).mpr (dvd_refl _))

/-- Both the nine-row expansion and its extension by the first omitted
term assume precisely 180 distinct vectors on the 529200 residue classes. -/
theorem Local.nine_count (ha : Local a) (hk : K=8 ∨ K=9) :
    (Set.range (vector a K)).ncard = 180 := by
  rw [ha.prefix_count,ha.nine_modulus hk,nine_divisor_count]

/-- A lookup on the gcd suffices. Only positive arguments dividing the
common period are needed to build the entire table. -/
theorem Local.nine_lookup (ha : Local a) (hk : K=8 ∨ K=9) (n : ℕ) :
    vector a K n = vector a K (n.gcd 529200) := by
  rw [ha.vector_eq_iff,ha.nine_modulus hk,Nat.gcd_eq_left (Nat.gcd_dvd_right _ _)]

end A002956.Power
