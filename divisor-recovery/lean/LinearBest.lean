import LinearMinimax
import Projection
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! # Exact reduction and attainment for arbitrary linear information

Once a target belongs to the span of rows indexed by divisors of m,
both the sample points and the observations can be restricted to that
finite divisor set without changing the best uniform error.
-/

namespace Minimax.Dictionary
open Finset
noncomputable section

variable {D : Dictionary} {S : Set ℕ} {m : ℕ} {f h : ℕ → ℝ}

theorem Linear.restrict (hf : D.Linear S f) (m : ℕ) :
    ∃ g, D.Linear (S ∩ {d | d ∣ m}) g ∧ ∀ n : ℕ, n ∣ m → g n = f n := by
  obtain ⟨s,v,hs,rfl⟩ := hf
  refine ⟨_,⟨s.filter (· ∣ m),v,?_,rfl⟩,?_⟩
  · intro d hd
    exact ⟨hs (mem_filter.mp hd).1,(mem_filter.mp hd).2⟩
  · intro n hn
    apply sum_subset (filter_subset _ _)
    intro d hd h'
    rw [D.zero (show ¬ d ∣ n from fun he => h' (mem_filter.mpr ⟨hd,he.trans hn⟩)),mul_zero]

theorem Linear.norming (hf : D.Linear {d | d ∣ m} f) (hm : 0 < m) {C : ℝ}
    (hb : ∀ n : ℕ, n ∣ m → |f n| ≤ C) : ∀ n, |f n| ≤ C := by
  intro n
  have ht := D.project_bound hm n f C hb
  rwa [D.project_fixed hm hf] at ht

variable (D)

/-- A best global approximant uses only observations in the divisor box.
Its error is a lower bound even when testing competitors only on the box. -/
theorem linear_minimum (hm : 0 < m) (S : Set ℕ) (hh : D.Linear {d | d ∣ m} h) :
    ∃ c : ℝ, (∃ f, D.Linear (S ∩ {d | d ∣ m}) f ∧ ∀ n, |h n - f n| ≤ c) ∧
      ∀ f, D.Linear S f → ∀ B : ℝ, (∀ n : ℕ, n ∣ m → |h n - f n| ≤ B) → c ≤ B := by
  letI : Nonempty ↥m.divisors := ⟨⟨m,Nat.mem_divisors_self _ hm.ne'⟩⟩
  let box : (ℕ → ℝ) → (↥m.divisors → ℝ) := fun f i => f i.val
  let V : Submodule ℝ (↥m.divisors → ℝ) :=
    { carrier := {y | ∃ f, D.Linear S f ∧ box f = y}
      zero_mem' := ⟨0,D.linear_zero S,rfl⟩
      add_mem' := by
        rintro _ _ ⟨f,hf,rfl⟩ ⟨g,hg,rfl⟩
        exact ⟨f+g,hf.add hg,rfl⟩
      smul_mem' := by
        rintro c _ ⟨f,hf,rfl⟩
        exact ⟨c • f,hf.smul c,rfl⟩ }
  obtain ⟨y,hy,he⟩ := V.closed_of_finiteDimensional.exists_infDist_eq_dist
    ⟨0,V.zero_mem⟩ (box h)
  change ∃ f, D.Linear S f ∧ box f = y at hy
  obtain ⟨f,hf,rfl⟩ := hy
  refine ⟨Metric.infDist (box h) (V : Set (↥m.divisors → ℝ)),?_,?_⟩
  · obtain ⟨g,hg,ha⟩ := hf.restrict m
    refine ⟨g,hg,(hh.sub (hg.mono Set.inter_subset_right)).norming hm ?_⟩
    intro n hn
    rw [Pi.sub_apply,ha n hn,he,dist_eq_norm]
    have hb := norm_le_pi_norm (box h - box f) (⟨n,Nat.mem_divisors.mpr ⟨hn,hm.ne'⟩⟩ : ↥m.divisors)
    rw [Real.norm_eq_abs] at hb
    exact hb
  · intro g hg B hb
    have hv : box g ∈ (V : Set (↥m.divisors → ℝ)) := ⟨g,hg,rfl⟩
    apply (Metric.infDist_le_dist_of_mem hv).trans
    rw [dist_eq_norm,pi_norm_le_iff_of_nonempty]
    intro i
    rw [Real.norm_eq_abs]
    exact hb i.val (Nat.mem_divisors.mp i.property).1

/-- Omitting any proper unitary divisor incurs a strictly positive gap,
uniformly over all finite linear combinations of the observed rows. -/
theorem linear_strict (hm : 0 < m) (hS : m ∉ S)
    (h : ¬ ∀ d : ℕ, d ∣ m → d.Coprime (m/d) → d ≠ m → d ∈ S) :
    ∃ c : ℝ, D.radius m < c ∧ ∀ f, D.Linear S f → ∀ B : ℝ,
      (∀ n : ℕ, n ∣ m → |D.w m n - f n| ≤ B) → c ≤ B := by
  obtain ⟨c,⟨f,hf,hb⟩,hl⟩ := D.linear_minimum hm S
    (D.linear_row (show m ∈ {d | d ∣ m} from dvd_refl _))
  refine ⟨c,lt_of_not_ge fun hc => h ?_,hl⟩
  exact D.linear_necessary hm hS (hf.mono Set.inter_subset_left) fun n _ => (hb n).trans hc

end
end Minimax.Dictionary
