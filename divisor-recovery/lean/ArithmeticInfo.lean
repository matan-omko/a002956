import Dictionary
import Mathlib.Tactic.Linarith
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! # Arbitrary observations and the first missing prime power

For the first lost row, the mixed indices do not help. The exact diameter
comes from two pure prime powers (one may be 1), even if all mixed indices
are observed. -/

namespace Minimax
open Finset

variable {S : Set ℕ} {p e m g i j : ℕ}

/-- Every finite set of observations leaves a gap. -/
theorem exists_first_missing (hS : S.Finite) : ∃ m, IsLeast (Missing S) m := by
  classical
  obtain ⟨b,hb⟩ := hS.bddAbove
  obtain ⟨p,hp,hq⟩ := Nat.exists_infinite_primes (b+1)
  have h : ∃ m, m ∈ Missing S := by
    refine ⟨p,p,1,hq,one_pos,(pow_one p).symm,?_⟩
    simpa [Seen] using (show p ∉ S from fun h => (Nat.not_succ_le_self b) (hp.trans (hb h)))
  exact ⟨Nat.find h, Nat.isLeast_find h⟩

theorem seen_before (hm : IsLeast (Missing S) m) (hp : p.Prime) (he : 0 < e)
    (hlt : p^e < m) : Seen S p e := by
  by_contra h
  exact (not_le.mpr hlt) (hm.2 ⟨p,e,hp,he,rfl,h⟩)

namespace Dictionary

variable (D : Dictionary)

def observe (S : Set ℕ) (n : ℕ) (d : S) := D.w d.1 n

theorem observe_eq_iff : D.observe S i = D.observe S j ↔ ∀ d ∈ S, D.w d i = D.w d j :=
  ⟨fun h d hd => congrFun h ⟨d,hd⟩, fun h => funext fun d => h _ d.2⟩

/-- A single prime-power row reports precisely two consecutive divisibility tests. -/
theorem prime_eq_iff (hp : p.Prime) (he : 0 < e) (i j : ℕ) :
    D.w (p^e) i = D.w (p^e) j ↔
      (p^e ∣ i ↔ p^e ∣ j) ∧ (p^(e+1) ∣ i ↔ p^(e+1) ∣ j) := by
  have ht (n : ℕ) : D.w (p^e) n = D.w (p^e) 0 ↔ p^(e+1) ∣ n := by
    refine ⟨fun h => ?_, D.tail hp he⟩
    have hd := (D.ne_zero_iff_dvd (pow_pos hp.pos e) n).mp (h.symm ▸ (D.bounds hp he).1.ne')
    by_contra h'
    exact (D.bounds hp he).2.ne (h.symm.trans (D.peak hp he hd h'))
  constructor
  · intro h
    rw [← D.ne_zero_iff_dvd (pow_pos hp.pos e), ← D.ne_zero_iff_dvd (pow_pos hp.pos e),
      ← ht, ← ht, h]
    trivial
  · rintro ⟨h,h'⟩
    by_cases hi : p^e ∣ i
    · by_cases hj : p^(e+1) ∣ i
      · rw [D.tail hp he hj, D.tail hp he (h'.mp hj)]
      rw [D.peak hp he hi hj, D.peak hp he (h.mp hi) (mt h'.mpr hj)]
    rw [D.zero hi, D.zero (mt h.mpr hi)]

theorem periodic (hg : 0 < g) : Function.Periodic (D.w g) (g^2) := by
  induction g using Nat.recOnPosPrimePosCoprime with
  | h0 => omega
  | h1 => intro n; simp [D.one]
  | hp p e hp he =>
    intro n
    apply (D.prime_eq_iff hp he _ _).mpr
    rw [← pow_mul]
    exact ⟨Nat.dvd_add_left (pow_dvd_pow p (by omega)), Nat.dvd_add_left (pow_dvd_pow p (by omega))⟩
  | h a b ha hb hc ih jh =>
    have ha' : 0 < a := by omega
    have hb' : 0 < b := by omega
    intro n
    rw [mul_pow, D.mul ha' hb' hc, D.mul ha' hb' hc]
    have h₁ : Function.Periodic (D.w a) (a^2*b^2) := by
      rw [mul_comm]
      exact (ih ha').nat_mul _
    have h₂ : Function.Periodic (D.w b) (a^2*b^2) := (jh hb').nat_mul _
    rw [h₁ n, h₂ n]

theorem observe_periodic (hS : S.Finite) (h0 : 0 ∉ S) :
    ∃ p : ℕ, 0 < p ∧ Function.Periodic (D.observe S) p := by
  classical
  have hp (d : ℕ) (hd : d ∈ S) : 0 < d := Nat.pos_of_ne_zero fun h => h0 (h ▸ hd)
  refine ⟨∏ d ∈ hS.toFinset, d^2,
    Nat.pos_of_ne_zero (Finset.prod_ne_zero_iff.mpr (fun d hd =>
      (pow_pos (hp d (hS.mem_toFinset.mp hd)) _).ne')), ?_⟩
  intro n
  apply D.observe_eq_iff.mpr
  intro d hd
  obtain ⟨k, hk⟩ := dvd_prod_of_mem (fun g : ℕ => g^2) (hS.mem_toFinset.mpr hd)
  rw [hk, mul_comm]
  exact ((D.periodic (hp d hd)).nat_mul k) n

theorem info_seen (hp : p.Prime) (he : 0 < e) (hs : Seen S p e)
    (h : D.observe S i = D.observe S j) : D.w (p^e) i = D.w (p^e) j := by
  have ho := D.observe_eq_iff.mp h
  rcases hs with hs | ⟨hlt,h₁,h₂⟩
  · exact ho _ hs
  have hd := ((D.prime_eq_iff hp (show 0 < e-1 by omega) i j).mp (ho _ h₁)).2
  rw [Nat.sub_add_cancel he] at hd
  exact (D.prime_eq_iff hp he _ _).mpr ⟨hd,
    ((D.prime_eq_iff hp (Nat.succ_pos e) i j).mp (ho _ h₂)).1⟩

theorem info_before (hm : IsLeast (Missing S) m) (hg : 0 < g) (hlt : g < m)
    (heq : D.observe S i = D.observe S j) : D.w g i = D.w g j := by
  induction g using Nat.recOnPosPrimePosCoprime with
  | h0 => omega
  | h1 => rw [D.one, D.one]
  | hp p e hp he => exact D.info_seen hp he (seen_before hm hp he hlt) heq
  | h a b ha hb hc ih jh =>
    have ha' : 0 < a := by omega
    have hb' : 0 < b := by omega
    rw [D.mul ha' hb' hc, D.mul ha' hb' hc,
      ih ha' ((Nat.le_mul_of_pos_right a hb').trans_lt hlt),
      jh hb' ((Nat.le_mul_of_pos_left b ha').trans_lt hlt)]

/-- A level is known when some pure observation tests that valuation threshold. -/
def Known (S : Set ℕ) (p e : ℕ) : Prop := p^e ∈ S ∨ (1 < e ∧ p^(e-1) ∈ S)

/-- A missing level cannot be recovered even from all mixed rows.
The adjacent prime powers at the crossing have identical observations. -/
theorem crossing (hp : p.Prime) (he : 0 < e) (hu : ¬Known S p e) :
    D.observe S (p^e) = D.observe S (p^(e-1)) := by
  apply D.observe_eq_iff.mpr
  intro d hd
  by_cases h : d ∣ p^e
  · obtain ⟨t,ht,rfl⟩ := (Nat.dvd_prime_pow hp).mp h
    by_cases h0 : t = 0
    · simp [h0, D.one]
    have hne : t ≠ e := by
      rintro rfl
      exact hu (Or.inl hd)
    have hne' : t ≠ e-1 := by
      rintro rfl
      exact hu (Or.inr ⟨by omega,hd⟩)
    rw [D.tail hp (Nat.pos_of_ne_zero h0) (pow_dvd_pow p (by omega : t+1 ≤ e)),
      D.tail hp (Nat.pos_of_ne_zero h0) (pow_dvd_pow p (by omega : t+1 ≤ e-1))]
  rw [D.zero h, D.zero (show ¬d ∣ p^(e-1) from
    fun ht => h (ht.trans (pow_dvd_pow p (by omega))))]

theorem known_dvd (hp : p.Prime) (he : 0 < e) (hk : Known S p e)
    (ho : D.observe S i = D.observe S j) : p^e ∣ i ↔ p^e ∣ j := by
  rcases hk with hk|⟨he',hk⟩
  · exact ((D.prime_eq_iff hp he i j).mp (D.observe_eq_iff.mp ho _ hk)).1
  have hh := ((D.prime_eq_iff hp (show 0 < e-1 by omega) i j).mp
    (D.observe_eq_iff.mp ho _ hk)).2
  rwa [Nat.sub_add_cancel he] at hh

open Classical in
/-- Exact largest oscillation of a prime-power row at fixed observation. -/
noncomputable def primeGap (S : Set ℕ) (p e : ℕ) : ℝ :=
  if Seen S p e then 0
  else D.w (p^e) (p^e) - if Known S p e then D.w (p^e) 0 else 0

theorem prime_range (hp : p.Prime) (he : 0 < e) {n : ℕ} (hd : p^e ∣ n) :
    D.w (p^e) 0 ≤ D.w (p^e) n ∧ D.w (p^e) n ≤ D.w (p^e) (p^e) := by
  by_cases h : p^(e+1) ∣ n
  · rw [D.tail hp he h]
    exact ⟨le_rfl,(D.bounds hp he).2.le⟩
  rw [D.peak hp he hd h]
  exact ⟨(D.bounds hp he).2.le,le_rfl⟩

theorem primeGap_bound (hp : p.Prime) (he : 0 < e)
    (ho : D.observe S i = D.observe S j) :
    |D.w (p^e) i - D.w (p^e) j| ≤ D.primeGap S p e := by
  classical
  have hd := D.bounds hp he
  rw [primeGap]
  split
  · next h => simp [D.info_seen hp he h ho]
  split
  · next hk =>
    have h := D.known_dvd hp he hk ho
    by_cases hi : p^e ∣ i
    · have h₁ := D.prime_range hp he hi
      have h₂ := D.prime_range hp he (h.mp hi)
      rw [abs_le]
      constructor <;> linarith
    rw [D.zero hi, D.zero (mt h.mpr hi)]
    simp only [sub_zero,abs_zero]
    exact sub_nonneg.mpr hd.2.le
  · have h (n : ℕ) : 0 ≤ D.w (p^e) n ∧ D.w (p^e) n ≤ D.w (p^e) (p^e) := by
      by_cases hi : p^e ∣ n
      · obtain ⟨h₁,h₂⟩ := D.prime_range hp he hi
        exact ⟨hd.1.le.trans h₁,h₂⟩
      rw [D.zero hi]
      exact ⟨le_rfl, (hd.1.trans hd.2).le⟩
    rw [abs_le]
    constructor <;> linarith [h i,h j]

theorem primeGap_witness (S : Set ℕ) (hp : p.Prime) (he : 0 < e) :
    ∃ i j : ℕ, 0 < i ∧ 0 < j ∧ D.observe S i = D.observe S j ∧
      D.w (p^e) i - D.w (p^e) j = D.primeGap S p e := by
  classical
  rw [primeGap]
  split
  · exact ⟨1,1,one_pos,one_pos,rfl,sub_self _⟩
  next hs =>
    split
    · next hk =>
      have h : ¬Known S p (e+1) := by
        rintro (h|⟨_,h⟩)
        · exact hs (hk.elim Or.inl (fun hh => Or.inr ⟨hh.1,hh.2,h⟩))
        · exact hs (Or.inl h)
      exact ⟨p^e,p^(e+1),pow_pos hp.pos _,pow_pos hp.pos _,(D.crossing hp (by omega) h).symm,
        by rw [D.tail hp he (dvd_refl (p^(e+1)))]⟩
    · next hk =>
      have h : ¬p^e ∣ p^(e-1) := fun hd =>
        (not_le.mpr (Nat.pow_lt_pow_right hp.one_lt (by omega : e-1 < e)))
          (Nat.le_of_dvd (pow_pos hp.pos _) hd)
      exact ⟨p^e,p^(e-1),pow_pos hp.pos _,pow_pos hp.pos _,D.crossing hp he hk,
        by rw [D.zero h]⟩

theorem primeGap_pos_iff (hp : p.Prime) (he : 0 < e) :
    0 < D.primeGap S p e ↔ ¬Seen S p e := by
  classical
  by_cases h : Seen S p e
  · simp [primeGap,h]
  rw [primeGap,if_neg h,iff_true_intro h,iff_true]
  split
  · exact sub_pos.mpr (D.bounds hp he).2
  · rw [sub_zero]
    exact D.diag (pow_pos hp.pos _)

/-- Which individual prime powers are recoverable, for arbitrary observation sets. -/
theorem seen_iff (S : Set ℕ) (hp : p.Prime) (he : 0 < e) :
    Seen S p e ↔ ∀ i j, D.observe S i = D.observe S j → D.w (p^e) i = D.w (p^e) j := by
  refine ⟨fun hs _ _ ho => D.info_seen hp he hs ho, fun h => ?_⟩
  by_contra hn
  obtain ⟨i,j,_,_,ho,heq⟩ := D.primeGap_witness S hp he
  rw [h i j ho, sub_self] at heq
  exact ((D.primeGap_pos_iff hp he).mpr hn).ne heq

/-- At the first failure the diameter depends only on the missing index. -/
noncomputable def infoGap (m : ℕ) : ℝ :=
  D.w m m - (if m.Prime then 0 else D.w m 0)

theorem primeGap_eq (hp : p.Prime) (he : 0 < e)
    (hm : IsLeast (Missing S) (p^e)) : D.primeGap S p e = D.infoGap (p^e) := by
  classical
  have hno : ¬Seen S p e := by
    obtain ⟨q,f,hq,hf,heq,hbad⟩ := hm.1
    have hqp : q = p := (Nat.prime_dvd_prime_iff_eq hq hp).mp
      (hq.dvd_of_dvd_pow (heq.symm ▸ dvd_pow_self q hf.ne' : q ∣ p^e))
    subst q
    have hef := (Nat.pow_right_injective hp.one_lt) heq
    exact hef.symm ▸ hbad
  rw [primeGap,if_neg hno,infoGap]
  by_cases h1 : e = 1
  · subst e
    have h : ¬Known S p 1 := by simpa [Known,Seen] using hno
    rw [if_neg h, pow_one,if_pos hp]
  have hnp : ¬(p^e).Prime := fun h =>
    (Nat.pow_lt_pow_right hp.one_lt (show 1 < e by omega)).ne
      ((pow_one p).trans ((Nat.prime_dvd_prime_iff_eq hp h).mp (dvd_pow_self _ he.ne')))
  have hk : Known S p e := by
    have hs := seen_before hm hp (show 0 < e-1 by omega)
      (Nat.pow_lt_pow_right hp.one_lt (show e-1 < e by omega))
    rcases hs with hs | ⟨_,_,hs⟩
    · exact Or.inr ⟨by omega,hs⟩
    exact Or.inl (by rwa [Nat.sub_add_cancel he] at hs)
  rw [if_pos hk, if_neg hnp]

theorem infoGap_pos (hm : IsLeast (Missing S) m) : 0 < D.infoGap m := by
  obtain ⟨p,e,hp,he,rfl,h⟩ := hm.1
  rwa [← D.primeGap_eq hp he hm,D.primeGap_pos_iff hp he]

theorem info_bound (hm : IsLeast (Missing S) m) (ho : D.observe S i = D.observe S j) :
    |D.w m i - D.w m j| ≤ D.infoGap m := by
  obtain ⟨p,e,hp,he,rfl,_⟩ := hm.1
  rw [← D.primeGap_eq hp he hm]
  exact D.primeGap_bound hp he ho

theorem info_witness (hm : IsLeast (Missing S) m) :
    ∃ i j : ℕ, 0 < i ∧ 0 < j ∧ D.observe S i = D.observe S j ∧
      D.w m i - D.w m j = D.infoGap m := by
  obtain ⟨p,e,hp,he,rfl,_⟩ := hm.1
  rw [← D.primeGap_eq hp he hm]
  exact D.primeGap_witness S hp he

end Dictionary
end Minimax
