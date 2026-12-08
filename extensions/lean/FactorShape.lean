import DivisorGap

/-! Exact classification of integer families without intermediate divisors. -/
namespace A002956.ArithmeticLaw

/-- The hypothesis on n excludes only a bounded initial range. The same B
then controls the cofactor and compares the two large primes. -/
theorem factor_of_gap {B n : ℕ} (hB : 0 < B) (hn : B^6 < n) (h : Gap B n) :
    (∃ b p : ℕ, b ≤ B ∧ p.Prime ∧ n = b*p) ∨
    (∃ b p q : ℕ, b ≤ B ∧ p.Prime ∧ q.Prime ∧ p ≤ q ∧
      b*q ≤ B^2*p ∧ n = b*p*q) := by
  have hB6 : B ≤ B^6 := by simpa using Nat.pow_le_pow_right hB (show 1 ≤ 6 by decide)
  have large (d : ℕ) (hd : d ∣ n) (hBd : B < d) : B^2 < d := by
    by_contra hge
    have hsmall := le_of_not_gt hge
    have hu := (h d hd).resolve_left (not_le_of_gt hBd)
    apply (not_le_of_gt hn)
    calc
      n ≤ B^2 * d^2 := hu
      _ ≤ B^2 * (B^2)^2 := by gcongr
      _ = B^6 := by ring
  let S := (Finset.Icc 1 B).filter (fun b => b ∣ n)
  have hS : S.Nonempty := ⟨1, Finset.mem_filter.mpr
    ⟨Finset.mem_Icc.mpr ⟨le_rfl,hB⟩,one_dvd _⟩⟩
  let b := S.max' hS
  have hb := Finset.mem_filter.mp (S.max'_mem hS)
  have hb0 : 0 < b := (Finset.mem_Icc.mp hb.1).1
  have hbB : b ≤ B := (Finset.mem_Icc.mp hb.1).2
  obtain ⟨t,ht⟩ : b ∣ n := hb.2
  have ht0 : 0 < t := Nat.pos_of_ne_zero (by intro he; rw [he,mul_zero] at ht; omega)
  have ht1 : t ≠ 1 := by intro he; rw [he,mul_one] at ht; omega
  let p := t.minFac
  have hp : p.Prime := Nat.minFac_prime ht1
  have hpt : p ∣ t := Nat.minFac_dvd t
  have hpn : p ∣ n := by rw [ht]; exact dvd_mul_of_dvd_right hpt b
  have hbp : b*p ∣ n := by rw [ht]; exact Nat.mul_dvd_mul_left b hpt
  have hbp' : B < b*p := by
    have hlt : b < b*p := by
      simpa using Nat.mul_lt_mul_of_pos_left hp.one_lt hb0
    by_contra hge
    have hle := le_of_not_gt hge
    have hmem : b*p ∈ S := Finset.mem_filter.mpr
      ⟨Finset.mem_Icc.mpr ⟨by omega,hle⟩,hbp⟩
    exact (not_le_of_gt hlt) (Finset.le_max' S _ hmem)
  have hBp : B < p := by
    by_contra hge
    have hle := le_of_not_gt hge
    have hm : b*p ≤ B^2 := by rw [sq]; exact Nat.mul_le_mul hbB hle
    exact (not_le_of_gt (large _ hbp hbp')) hm
  have hBp2 := large p hpn hBp
  have hu := (h p hpn).resolve_left (not_le_of_gt hBp)
  obtain ⟨q,hq⟩ := hpt
  have hnq : n = b*p*q := by rw [ht,hq,mul_assoc]
  by_cases h1 : q = 1
  · exact Or.inl ⟨b,p,hbB,hp,by simpa [h1] using hnq⟩
  have hq0 : 0 < q := Nat.pos_of_ne_zero (by intro he; rw [he,mul_zero] at hq; omega)
  have hqt : q ∣ t := by rw [hq]; exact dvd_mul_left _ _
  have hmin (d : ℕ) (hd : d ∣ q) (h2 : 2 ≤ d) : p ≤ d :=
    Nat.minFac_le_of_dvd h2 (dvd_trans hd hqt)
  have hbound : b*q ≤ B^2*p := by
    apply le_of_mul_le_mul_right _ hp.pos
    calc
      b*q*p = n := by rw [hnq]; ring
      _ ≤ B^2*p^2 := hu
      _ = B^2*p*p := by ring
  have hqq : q < p^2 := by
    calc
      q ≤ b*q := Nat.le_mul_of_pos_left q hb0
      _ ≤ B^2*p := hbound
      _ < p*p := Nat.mul_lt_mul_of_pos_right hBp2 hp.pos
      _ = p^2 := by ring
  have hprime : q.Prime := by
    by_contra hc
    have hm := hmin _ (Nat.minFac_dvd q) (Nat.minFac_prime h1).two_le
    exact (not_le_of_gt hqq) ((Nat.pow_le_pow_left hm 2).trans (Nat.minFac_sq_le_self hq0 hc))
  exact Or.inr ⟨b,p,q,hbB,hp,hprime,hmin q (dvd_refl q) hprime.two_le,hbound,hnq⟩

theorem gap_shape {B n : ℕ} (hB : 0 < B) (hn : 0 < n) (h : Gap B n) :
    Shape (B^6) n := by
  by_cases hl : n ≤ B^6
  · exact Or.inl hl
  have h6 : B ≤ B^6 := by simpa using Nat.pow_le_pow_right hB (show 1 ≤ 6 by decide)
  have h26 : B^2 ≤ B^6 := Nat.pow_le_pow_right hB (by decide)
  rcases factor_of_gap hB (lt_of_not_ge hl) h with ⟨b,p,hb,hp,e⟩ | ⟨b,p,q,hb,hp,hq,hpq,hc,e⟩
  · exact Or.inr (Or.inl ⟨b,p,hb.trans h6,hp,e⟩)
  · have hb0 : 0 < b := Nat.pos_of_ne_zero (by intro he; simp [he] at e; omega)
    exact Or.inr (Or.inr ⟨b,p,q,hb.trans h6,hp,hq,hpq,
      (Nat.le_mul_of_pos_left q hb0).trans (hc.trans (Nat.mul_le_mul_right p h26)),e⟩)

private theorem strip_prime {d a p : ℕ} (hp : p.Prime) (hd : 0 < d)
    (h : d ∣ a*p) (hlt : d < p) : d ∣ a := by
  have hc : p.Coprime d :=
    hp.coprime_iff_not_dvd.mpr (fun h' => (not_le_of_gt hlt) (Nat.le_of_dvd hd h'))
  exact hc.symm.dvd_of_dvd_mul_right h

private theorem gap_of_pair {B n b p q : ℕ} (hn : 0 < n) (hb : b ≤ B)
    (hp : p.Prime) (hq : q = 1 ∨ q.Prime ∧ p ≤ q)
    (hc : b*q ≤ B^2*p) (e : n = b*p*q) : Gap B n := by
  intro d hd
  have hd0 := Nat.pos_of_dvd_of_pos hd hn
  by_cases hle : d ≤ B
  · exact Or.inl hle
  right
  have hb0 : 0 < b := Nat.pos_of_ne_zero (by intro he; simp [he] at e; omega)
  rw [e] at hd ⊢
  have hp' : p ≤ d := by
    by_contra! hlt
    have hdp : d ∣ b*p := by
      rcases hq with h1 | ⟨hq,hpq⟩
      · simpa [h1] using hd
      · exact strip_prime hq hd0 hd (hlt.trans_le hpq)
    exact hle ((Nat.le_of_dvd hb0 (strip_prime hp hd0 hdp hlt)).trans hb)
  calc
    b*p*q = b*q*p := by ring
    _ ≤ B^2*p*p := Nat.mul_le_mul_right p hc
    _ = B^2*p^2 := by ring
    _ ≤ B^2*d^2 := by gcongr

private theorem gap_of_one {B n b p : ℕ} (hn : 0 < n) (hb : b ≤ B)
    (hp : p.Prime) (e : n = b*p) : Gap B n := by
  have hb0 : 0 < b := Nat.pos_of_ne_zero (by intro he; simp [he] at e; omega)
  have hB2 : B ≤ B^2 := by
    simpa using Nat.pow_le_pow_right (hb0.trans_le hb) (show 1 ≤ 2 by decide)
  exact gap_of_pair hn hb hp (Or.inl rfl)
    (by rw [mul_one]; exact hb.trans (hB2.trans (Nat.le_mul_of_pos_right _ hp.pos)))
    (by simpa using e)

/-- Exact pointwise form, with the same threshold on both sides. -/
theorem gap_iff_factor {B n : ℕ} (hB : 0 < B) (hn : B^6 < n) :
    Gap B n ↔
    (∃ b p : ℕ, b ≤ B ∧ p.Prime ∧ n = b*p) ∨
    (∃ b p q : ℕ, b ≤ B ∧ p.Prime ∧ q.Prime ∧ p ≤ q ∧
      b*q ≤ B^2*p ∧ n = b*p*q) := by
  refine ⟨factor_of_gap hB hn, ?_⟩
  have hn' : 0 < n := by omega
  rintro (⟨b,p,hb,hp,e⟩ | ⟨b,p,q,hb,hp,hq,hpq,hc,e⟩)
  · exact gap_of_one hn' hb hp e
  · exact gap_of_pair hn' hb hp (Or.inr ⟨hq,hpq⟩) hc e

theorem shape_gap {K n : ℕ} (hn : 0 < n) (h : Shape K n) : Gap K n := by
  rcases h with hsmall | ⟨b,p,hb,hp,e⟩ | ⟨b,p,q,hb,hp,hq,hpq,hc,e⟩
  · exact fun _ hd => Or.inl ((Nat.le_of_dvd hn hd).trans hsmall)
  · exact gap_of_one hn hb hp e
  · exact gap_of_pair hn hb hp (Or.inr ⟨hq,hpq⟩)
      ((Nat.mul_le_mul hb hc).trans_eq (by ring)) e

open Filter

/-- An exact classification on any family of positive integers. -/
theorem gap_iff_shape {α : Type*} {l : Filter α} {u : α → ℕ}
    (hp : ∀ᶠ i in l, 0 < u i) :
    (∃ B : ℕ, 0 < B ∧ ∀ᶠ i in l, Gap B (u i)) ↔
    (∃ K : ℕ, 0 < K ∧ ∀ᶠ i in l, Shape K (u i)) := by
  constructor
  · rintro ⟨B,hB,h⟩
    exact ⟨B^6, by positivity, (hp.and h).mono fun _ ⟨hn,hg⟩ => gap_shape hB hn hg⟩
  · rintro ⟨K,hK,h⟩
    exact ⟨K,hK, (hp.and h).mono fun _ ⟨hn,hs⟩ => shape_gap hn hs⟩

end A002956.ArithmeticLaw
