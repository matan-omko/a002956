import A002956.SignTotient
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.Order.Filter.AtTopBot.Archimedean
import Mathlib.Order.Filter.AtTopBot.Finite
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Tactic.FieldSimp

/-!
# The finite limits at the scale √n

The limiting values above c - 2 are isolated. The whole complementary ray is
realized by products of distinct primes with prescribed limiting quotient.
-/

namespace A002956.Sign
open Filter Topology

private theorem mul_top {p q : ℕ → ℕ} (hp : Tendsto p atTop atTop)
    (hq : Tendsto q atTop atTop) :
    Tendsto (fun i => p i * q i) atTop atTop := by
  apply tendsto_atTop_mono' _ _ hp
  filter_upwards [hq.eventually (eventually_gt_atTop 0)] with i hi
  exact Nat.le_mul_of_pos_right _ hi

private theorem gap_as_ratio {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q) :
    gap (p * q) = Real.sqrt ((q : ℝ) / p) + 1 / Real.sqrt ((q : ℝ) / p)
      - 1 / Real.sqrt (↑(p * q) : ℝ) := by
  have h₁ : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have h₂ : (0 : ℝ) < q := by exact_mod_cast hq.pos
  have hs₁ := Real.sqrt_pos.mpr h₁
  have hs₂ := Real.sqrt_pos.mpr h₂
  rw [gap_mul hp hq hne, Nat.cast_mul, Real.sqrt_mul h₁.le, Real.sqrt_div h₂.le]
  field_simp
  nlinarith [Real.sq_sqrt h₁.le, Real.sq_sqrt h₂.le]

private theorem totient_from_gap {n : ℕ} (hn : 0 < n) :
    1 - gap n / Real.sqrt n = (n.totient : ℝ) / n := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  rw [gap, div_div, ← sq, Real.sq_sqrt hn'.le]
  field_simp

/-- The arithmetic limit along distinct semiprimes of a prescribed shape. -/
theorem semiprime_limit (D : ℕ → ℝ) (c : ℝ)
    (hD : Tendsto (fun n : ℕ => D n - ((n.totient : ℝ) / n * c -
      ((n : ℝ) - n.totient) / Real.sqrt n))
      (atTop ⊓ 𝓟 {n : ℕ | Nat.Coprime n 6}) (𝓝 0))
    (p q : ℕ → ℕ) (t : ℝ) (ht : 1 ≤ t)
    (hp : Tendsto p atTop atTop) (hq : Tendsto q atTop atTop)
    (hprime : ∀ᶠ i in atTop, (p i).Prime ∧ (q i).Prime ∧ p i ≠ q i)
    (hr : Tendsto (fun i => (q i : ℝ) / p i) atTop (𝓝 t)) :
    Tendsto (fun i => D (p i * q i)) atTop (𝓝 (c - (Real.sqrt t + 1 / Real.sqrt t))) := by
  let u (i : ℕ) := p i * q i
  have hu : Tendsto u atTop atTop := mul_top hp hq
  have huc : Tendsto u atTop (atTop ⊓ 𝓟 {n : ℕ | Nat.Coprime n 6}) := by
    refine tendsto_inf.mpr ⟨hu, tendsto_principal.mpr ?_⟩
    filter_upwards [hprime, hp.eventually (eventually_gt_atTop 6),
      hq.eventually (eventually_gt_atTop 6)] with i hi hpi hqi
    exact Nat.coprime_mul_iff_left.mpr
      ⟨prime_coprime_six hi.1 hpi, prime_coprime_six hi.2.1 hqi⟩
  have hs : Tendsto (fun i => Real.sqrt (u i)) atTop atTop := by
    refine tendsto_atTop.mpr fun b => ?_
    filter_upwards [((tendsto_natCast_atTop_atTop (R := ℝ)).comp hu).eventually
      (eventually_ge_atTop (b^2))] with i hi
    exact Real.le_sqrt_of_sq_le hi
  have hrt : Real.sqrt t ≠ 0 := (Real.sqrt_pos.mpr (by linarith : 0 < t)).ne'
  have hg : Tendsto (fun i => gap (u i)) atTop (𝓝 (Real.sqrt t + 1 / Real.sqrt t)) := by
    have h := (hr.sqrt.add ((tendsto_const_nhds (x := (1 : ℝ))).div hr.sqrt hrt)).sub
      (hs.const_div_atTop 1)
    rw [sub_zero] at h
    refine h.congr' ?_
    filter_upwards [hprime] with i hi
    exact (gap_as_ratio hi.1 hi.2.1 hi.2.2).symm
  have hφ : Tendsto (fun i => ((u i).totient : ℝ) / u i) atTop (𝓝 1) := by
    have h := (tendsto_const_nhds (x := (1 : ℝ))).sub (hg.div_atTop hs)
    rw [sub_zero] at h
    refine h.congr' ?_
    filter_upwards [hu.eventually (eventually_gt_atTop 0)] with i hi
    exact totient_from_gap hi
  have h := (hD.comp huc).add ((hφ.mul_const c).sub hg)
  rw [one_mul, zero_add] at h
  refine h.congr' ?_
  exact Eventually.of_forall fun i => sub_add_cancel _ _

/-- A sequence converging to a different limit eventually avoids this part of the domain. -/
private theorem avoids {f : ℕ → ℝ} {u : ℕ → ℕ} {a b : ℝ} {s : Set ℕ}
    (hu : Tendsto u atTop atTop) (hx : Tendsto (fun i => f (u i)) atTop (𝓝 a))
    (hs : Tendsto f (atTop ⊓ 𝓟 s) (𝓝 b)) (hne : a ≠ b) :
    ∀ᶠ i in atTop, u i ∉ s := by
  rcases lt_or_gt_of_ne hne with h | h
  · obtain ⟨m, h₁, h₂⟩ := exists_between h
    filter_upwards [(tendsto_order.mp hx).2 m h₁,
      hu.eventually (eventually_inf_principal.mp ((tendsto_order.mp hs).1 m h₂))]
      with i hi hj
    exact fun hmem => not_le_of_gt hi (hj hmem).le
  · obtain ⟨m, h₁, h₂⟩ := exists_between h
    filter_upwards [(tendsto_order.mp hx).1 m h₂,
      hu.eventually (eventually_inf_principal.mp ((tendsto_order.mp hs).2 m h₁))]
      with i hi hj
    exact fun hmem => not_le_of_gt hi (hj hmem).le

private theorem ratio_for_deficit (y : ℝ) (hy : 2 ≤ y) :
    ∃ t : ℝ, 1 ≤ t ∧ Real.sqrt t + 1 / Real.sqrt t = y := by
  let r := (y + Real.sqrt (y^2 - 4)) / 2
  have hr : 1 ≤ r := by unfold r; linarith [Real.sqrt_nonneg (y^2 - 4)]
  have hr' : 0 < r := by linarith
  refine ⟨r^2, by nlinarith, ?_⟩
  rw [Real.sqrt_sq hr'.le, ← eq_sub_iff_add_eq', div_eq_iff hr'.ne']
  have hs := Real.sq_sqrt (show 0 ≤ y^2 - 4 by nlinarith)
  unfold r
  nlinarith

/-- All finite subsequential limits. The only number-theoretic input for realization
of the continuous part is the existence of distinct primes with a prescribed limiting ratio. -/
theorem spectrum (D : ℕ → ℝ) (c : ℝ)
    (hp : Tendsto D (atTop ⊓ 𝓟 {n : ℕ | n.Prime}) (𝓝 c))
    (hs : Tendsto D (atTop ⊓ 𝓟 {n : ℕ | primeSquare n}) (𝓝 (c-1)))
    (ho : ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
      ¬ n.Prime → ¬ primeSquare n → D n ≤ c - 2 + ε)
    (hpq : ∀ (p q : ℕ → ℕ) (t : ℝ), 1 ≤ t → Tendsto p atTop atTop → Tendsto q atTop atTop →
      (∀ᶠ i in atTop, (p i).Prime ∧ (q i).Prime ∧ p i ≠ q i) →
      Tendsto (fun i => (q i : ℝ) / p i) atTop (𝓝 t) →
      Tendsto (fun i => D (p i * q i)) atTop (𝓝 (c - (Real.sqrt t + 1 / Real.sqrt t))))
    (hratio : ∀ t : ℝ, 1 ≤ t → ∃ p q : ℕ → ℕ,
      Tendsto p atTop atTop ∧ Tendsto q atTop atTop ∧
      (∀ᶠ i in atTop, (p i).Prime ∧ (q i).Prime ∧ p i ≠ q i) ∧
      Tendsto (fun i => (q i : ℝ) / p i) atTop (𝓝 t))
    (x : ℝ) :
    (∃ u : ℕ → ℕ, Tendsto u atTop atTop ∧ Tendsto (fun i => D (u i)) atTop (𝓝 x)) ↔
      x ≤ c - 2 ∨ x = c - 1 ∨ x = c := by
  constructor
  · rintro ⟨u, hu, hx⟩
    by_cases h₁ : x = c
    · exact Or.inr (Or.inr h₁)
    by_cases h₂ : x = c - 1
    · exact Or.inr (Or.inl h₂)
    left
    by_contra! h
    obtain ⟨m, hm, hmx⟩ := exists_between h
    obtain ⟨i, hpi, hsi, hi, hmi⟩ := ((avoids hu hx hp h₁).and
      ((avoids hu hx hs h₂).and ((hu.eventually (ho (m - (c - 2)) (sub_pos.mpr hm))).and
      ((tendsto_order.mp hx).1 m hmx)))).exists
    have hb := hi hpi hsi
    linarith
  · intro hx
    choose p hge hprime using Nat.exists_infinite_primes
    have hp' : Tendsto p atTop atTop := tendsto_atTop_mono hge tendsto_id
    rcases hx with hx | rfl | rfl
    · obtain ⟨t, ht, he⟩ := ratio_for_deficit (c-x) (by linarith)
      obtain ⟨r, s, hr, hs', hpr, hlim⟩ := hratio t ht
      have h := hpq r s t ht hr hs' hpr hlim
      rw [he, sub_sub_cancel] at h
      exact ⟨_, mul_top hr hs', h⟩
    · have hf : Tendsto (fun i => p i ^ 2) atTop atTop := by
        simpa only [sq] using mul_top hp' hp'
      refine ⟨_, hf, hs.comp (tendsto_inf.mpr ⟨hf, tendsto_principal.mpr ?_⟩)⟩
      exact Eventually.of_forall fun i => ⟨p i, hprime i, rfl⟩
    · refine ⟨p, hp', hp.comp (tendsto_inf.mpr ⟨hp', tendsto_principal.mpr ?_⟩)⟩
      exact Eventually.of_forall hprime

/-- Taking a further subsequence gives strictly increasing indices. -/
theorem strict_subsequence_iff (D : ℕ → ℝ) (x : ℝ) :
    (∃ u : ℕ → ℕ, StrictMono u ∧ Tendsto (fun i => D (u i)) atTop (𝓝 x)) ↔
    (∃ u : ℕ → ℕ, Tendsto u atTop atTop ∧ Tendsto (fun i => D (u i)) atTop (𝓝 x)) := by
  constructor
  · rintro ⟨u, hu, hx⟩
    exact ⟨u, hu.tendsto_atTop, hx⟩
  · rintro ⟨u, hu, hx⟩
    obtain ⟨v, hv, huv⟩ := strictMono_subseq_of_tendsto_atTop hu
    exact ⟨u ∘ v, huv, hx.comp hv.tendsto_atTop⟩

end A002956.Sign
