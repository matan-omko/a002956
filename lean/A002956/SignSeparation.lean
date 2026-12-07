import A002956.SignTotient
import Mathlib.Order.Filter.AtTopBot.Archimedean
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Tactic.FieldSimp

/-!
# Separating the two positive limits

The same argument applies to any partition correction with coefficient in (1, 2).
On the moduli coprime to six we keep the totient deficit explicit.  Elsewhere
the normalized difference tends to minus infinity.
-/

namespace A002956.Sign
open Filter Topology

private theorem sqrt_grows : Tendsto (fun n : ℕ => Real.sqrt n) atTop atTop := by
  refine tendsto_atTop.2 fun x => ?_
  filter_upwards [tendsto_natCast_atTop_atTop.eventually
    (eventually_ge_atTop (x ^ 2))] with n hn
  exact (le_abs_self x).trans ((Real.sqrt_sq_eq_abs x) ▸ Real.sqrt_le_sqrt hn :
    |x| ≤ Real.sqrt n)

private theorem inv_sqrt_zero :
    Tendsto (fun n : ℕ => 1 / Real.sqrt n) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop sqrt_grows

variable {D : ℕ → ℝ} {c : ℝ}

/-- A convergent deficit gives a limit of the normalized difference. -/
theorem limit_from_gap
    (ha : Tendsto (fun n : ℕ => D n - ((n.totient : ℝ) / n * c - gap n))
      (atTop ⊓ 𝓟 {n : ℕ | Nat.Coprime n 6}) (𝓝 0))
    {s : Set ℕ} (hs : ∀ᶠ n in atTop, n ∈ s → Nat.Coprime n 6)
    {r : ℝ} (hg : Tendsto gap (atTop ⊓ 𝓟 s) (𝓝 r)) :
    Tendsto D (atTop ⊓ 𝓟 s) (𝓝 (c - r)) := by
  have hf : atTop ⊓ 𝓟 s ≤ atTop ⊓ 𝓟 {n : ℕ | Nat.Coprime n 6} :=
    le_inf inf_le_left (le_principal_iff.mpr (eventually_inf_principal.mpr hs))
  have ht : Tendsto (fun n : ℕ => (n.totient : ℝ) / n) (atTop ⊓ 𝓟 s) (𝓝 1) := by
    have h := (hg.div_atTop (sqrt_grows.mono_left inf_le_left)).const_sub 1
    rw [sub_zero] at h
    apply h.congr'
    apply eventually_inf_principal.mpr
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn _
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    rw [gap, div_div, ← sq, Real.sq_sqrt hn'.le]
    field_simp
  have h := (ha.mono_left hf).add ((ht.mul_const c).sub hg)
  simpa only [one_mul, zero_add, sub_add_cancel] using h

theorem prime_limit
    (ha : Tendsto (fun n : ℕ => D n - ((n.totient : ℝ) / n * c - gap n))
      (atTop ⊓ 𝓟 {n : ℕ | Nat.Coprime n 6}) (𝓝 0)) :
    Tendsto D (atTop ⊓ 𝓟 {n : ℕ | n.Prime}) (𝓝 c) := by
  have hs : ∀ᶠ n : ℕ in atTop, n ∈ {m : ℕ | m.Prime} → Nat.Coprime n 6 := by
    filter_upwards [eventually_gt_atTop 6] with n hn hp
    exact prime_coprime_six hp hn
  have hg : Tendsto gap (atTop ⊓ 𝓟 {n : ℕ | n.Prime}) (𝓝 0) := by
    apply (inv_sqrt_zero.mono_left inf_le_left).congr'
    exact eventually_inf_principal.mpr (Eventually.of_forall fun _ hp => (gap_prime hp).symm)
  simpa using limit_from_gap ha hs hg

theorem primeSquare_limit
    (ha : Tendsto (fun n : ℕ => D n - ((n.totient : ℝ) / n * c - gap n))
      (atTop ⊓ 𝓟 {n : ℕ | Nat.Coprime n 6}) (𝓝 0)) :
    Tendsto D (atTop ⊓ 𝓟 {n : ℕ | primeSquare n}) (𝓝 (c-1)) := by
  apply limit_from_gap ha
  · filter_upwards [eventually_gt_atTop 36] with n hn hs
    obtain ⟨p, hp, rfl⟩ := (hs : primeSquare n)
    exact (prime_coprime_six hp (by nlinarith)).pow_left 2
  · apply tendsto_const_nhds.congr'
    exact eventually_inf_principal.mpr (Eventually.of_forall fun _ hs => (gap_primeSquare hs).symm)

theorem other_bound
    (ha : Tendsto (fun n : ℕ => D n - ((n.totient : ℝ) / n * c - gap n))
      (atTop ⊓ 𝓟 {n : ℕ | Nat.Coprime n 6}) (𝓝 0))
    (hb : Tendsto D (atTop ⊓ 𝓟 {n : ℕ | ¬ Nat.Coprime n 6}) atBot)
    (hc : 0 ≤ c) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n in atTop, ¬ n.Prime → ¬ primeSquare n → D n ≤ c - 2 + ε := by
  have hh := half_pos hε
  filter_upwards [eventually_inf_principal.mp (ha.eventually_le_const hh),
    eventually_inf_principal.mp (hb.eventually (eventually_le_atBot (c - 2 + ε))),
    inv_sqrt_zero.eventually_le_const hh, eventually_ge_atTop 64] with n h hbad hi hn hp hs
  by_cases hcop : Nat.Coprime n 6
  · have ht : (n.totient : ℝ) / n ≤ 1 := by
      apply (div_le_iff₀ (by exact_mod_cast (show 0 < n by omega) : (0 : ℝ) < n)).2
      rw [one_mul]
      exact_mod_cast Nat.totient_le n
    linarith [mul_le_of_le_one_left hc ht, gap_lower hn hp hs, h hcop]
  · exact hbad hcop

theorem separate
    (ha : Tendsto (fun n : ℕ => D n - ((n.totient : ℝ) / n * c - gap n))
      (atTop ⊓ 𝓟 {n : ℕ | Nat.Coprime n 6}) (𝓝 0))
    (hb : Tendsto D (atTop ⊓ 𝓟 {n : ℕ | ¬ Nat.Coprime n 6}) atBot)
    (hc : 1 < c ∧ c < 2) :
    ∀ᶠ n : ℕ in atTop, (0 < D n ↔ n.Prime ∨ primeSquare n) ∧
      (D n < 0 ↔ ¬ n.Prime ∧ ¬ primeSquare n) := by
  have h0 : 0 < c := by linarith [hc.1]
  have h1 : 0 < c - 1 := by linarith [hc.1]
  filter_upwards [eventually_inf_principal.mp ((prime_limit ha).eventually_const_lt h0),
    eventually_inf_principal.mp ((primeSquare_limit ha).eventually_const_lt h1),
    other_bound ha hb h0.le ((2-c)/2) (by linarith [hc.2])] with n hp hs ho
  by_cases h : n.Prime
  · simp [h, hp h, (hp h).le]
  by_cases h' : primeSquare n
  · simp [h', hs h', (hs h').le]
  have hneg : D n < 0 := by linarith [ho h h', hc.2]
  simp [h, h', hneg, hneg.le]

end A002956.Sign
