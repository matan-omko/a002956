import Mathlib.Algebra.GCDMonoid.Nat
import Mathlib.Order.Bounds.Defs
import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.NumberTheory.Divisors

/-!
# Which order tests are determined by other order tests?

A meet suffices. No finiteness, completeness, distributivity, ambient join or
numerical structure is required. For divisibility the answer is the fixed
point test for an explicit LCM projection, even for an infinite observation set.
-/

namespace Minimax.Hull

section Semilattice
variable {α : Type*} [SemilatticeInf α]

/-- A principal upper set is a union of observation classes exactly when its
generator is the least upper bound of the observed elements below it. -/
theorem recover_iff_isLUB (S : Set α) (g : α) :
    (∀ x y : α, (∀ d ∈ S, d ≤ x ↔ d ≤ y) → (g ≤ x ↔ g ≤ y)) ↔
    IsLUB {d | d ∈ S ∧ d ≤ g} g := by
  constructor
  · intro h
    refine ⟨fun _ hd => hd.2, ?_⟩
    intro y hy
    have he : ∀ d ∈ S, d ≤ g ↔ d ≤ g ⊓ y := fun d hd =>
      ⟨fun hg => le_inf hg (hy ⟨hd,hg⟩), fun hi => hi.trans inf_le_left⟩
    exact ((h g (g ⊓ y) he).mp le_rfl).trans inf_le_right
  · intro h x y he
    exact ⟨fun hx => h.2 (fun _ hd => (he _ hd.1).mp (hd.2.trans hx)),
           fun hy => h.2 (fun _ hd => (he _ hd.1).mpr (hd.2.trans hy))⟩

end Semilattice

open Finset

/-- The observed divisibility tests have the same answers. -/
def Same (S : Set ℕ) (x y : ℕ) := ∀ d ∈ S, d ∣ x ↔ d ∣ y

/-- LCM of all observed divisors of a positive input. Only that finite set
of divisors is needed, even when the observation set is infinite. -/
noncomputable def projection (S : Set ℕ) (n : ℕ) : ℕ := by
  classical
  exact (n.divisors.filter (· ∈ S)).lcm id

variable {S : Set ℕ} {g x y : ℕ}

theorem projection_dvd_iff (hx : 0 < x) :
    projection S x ∣ y ↔ ∀ d ∈ S, d ∣ x → d ∣ y := by
  classical
  rw [projection, Finset.lcm_dvd_iff]
  simp only [mem_filter, Nat.mem_divisors, hx.ne', ne_eq, not_false_eq_true,
    and_true, id_eq]
  exact ⟨fun h d hs hd => h d ⟨hd,hs⟩, fun h d hd => h d hd.2 hd.1⟩

theorem projection_dvd (S : Set ℕ) (hx : 0 < x) : projection S x ∣ x :=
  (projection_dvd_iff hx).mpr fun _ _ h => h

theorem projection_pos (S : Set ℕ) (hx : 0 < x) : 0 < projection S x :=
  Nat.pos_of_dvd_of_pos (projection_dvd S hx) hx

/-- The LCM is the least member of the observation class under divisibility. -/
theorem same_projection (S : Set ℕ) (hx : 0 < x) : Same S x (projection S x) := by
  intro d hd
  exact ⟨(projection_dvd_iff hx).mp dvd_rfl d hd,
    fun h => h.trans (projection_dvd S hx)⟩

theorem same_iff_projection_eq (hx : 0 < x) (hy : 0 < y) :
    Same S x y ↔ projection S x = projection S y := by
  constructor
  · intro h
    apply Nat.dvd_antisymm
    · exact (projection_dvd_iff hx).mpr fun d hd hx' =>
        (same_projection S hy d hd).mp ((h d hd).mp hx')
    · exact (projection_dvd_iff hy).mpr fun d hd hy' =>
        (same_projection S hx d hd).mp ((h d hd).mpr hy')
  · intro he d hd
    exact (same_projection S hx d hd).trans (he ▸ (same_projection S hy d hd).symm)

theorem projection_idem (S : Set ℕ) (hx : 0 < x) :
    projection S (projection S x) = projection S x :=
  ((same_iff_projection_eq hx (projection_pos S hx)).mp (same_projection S hx)).symm

/-- For a failed test, the indistinguishable pair is always the query itself
and the least member of its observation class. -/
theorem recover_dvd_iff (S : Set ℕ) (hg : 0 < g) :
    (∀ x y : ℕ, 0 < x → 0 < y → Same S x y → (g ∣ x ↔ g ∣ y)) ↔
    projection S g = g := by
  constructor
  · intro h
    exact Nat.dvd_antisymm (projection_dvd S hg)
      ((h g _ hg (projection_pos S hg) (same_projection S hg)).mp dvd_rfl)
  · intro he x y _ _ h
    have hxy : projection S g ∣ x ↔ projection S g ∣ y := by
      rw [projection_dvd_iff hg, projection_dvd_iff hg]
      exact ⟨fun hx d hd hdg => (h d hd).mp (hx d hd hdg),
             fun hy d hd hdg => (h d hd).mpr (hy d hd hdg)⟩
    rwa [he] at hxy


section Compatible
variable {Y : Type*} {obs : ℕ → Y}

/-- Equality of observations survives taking a gcd with any positive input. -/
def Compatible (obs : ℕ → Y) : Prop :=
  ∀ ⦃x y z : ℕ⦄, 0 < x → 0 < y → 0 < z → obs x = obs y → obs (x.gcd z) = obs (y.gcd z)

/-- Gcd compatibility characterizes exactly the observations whose fibers
can be represented by conjunctions of divisibility tests. -/
theorem compatible_iff (obs : ℕ → Y) :
    Compatible obs ↔ ∃ D : Set ℕ, ∀ x y : ℕ, 0 < x → 0 < y → (obs x = obs y ↔ Same D x y) := by
  classical
  constructor
  · intro hc
    let D : Set ℕ := {d | 0 < d ∧ ∀ a, 0 < a → obs d = obs a → d ≤ a}
    have detect {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (h : obs a = obs b) :
        ∀ d ∈ D, d ∣ a → d ∣ b := by
      intro d hd hda
      have e := hc ha hb hd.1 h
      rw [Nat.gcd_eq_right hda] at e
      have he := hd.2 _ (Nat.gcd_pos_of_pos_left d hb) e
      exact (le_antisymm he (Nat.le_of_dvd hd.1 (Nat.gcd_dvd_right _ _))).symm ▸
        Nat.gcd_dvd_left b d
    have meet {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (h : Same D a b) :
        obs a = obs (a.gcd b) := by
      have ex : ∃ d, 0 < d ∧ obs a = obs d := ⟨a,ha,rfl⟩
      obtain ⟨hd,he⟩ := Nat.find_spec ex
      have hD : Nat.find ex ∈ D := ⟨hd,fun i hi e => Nat.find_min' ex ⟨hi,he.trans e⟩⟩
      have hd' := (h _ hD).mp (detect hd ha he.symm _ hD dvd_rfl)
      rw [hc ha hd hb he, Nat.gcd_eq_left hd', ← he]
    refine ⟨D,fun x y hx hy => ⟨fun h d hd =>
      ⟨detect hx hy h d hd,detect hy hx h.symm d hd⟩,fun h => ?_⟩⟩
    rw [meet hx hy h, meet hy hx (fun d hd => (h d hd).symm), Nat.gcd_comm]
  · rintro ⟨D,h⟩ x y z hx hy hz he
    apply (h _ _ (Nat.gcd_pos_of_pos_left z hx) (Nat.gcd_pos_of_pos_left z hy)).mpr
    intro d hd
    rw [Nat.dvd_gcd_iff,Nat.dvd_gcd_iff,(h x y hx hy).mp he d hd]

end Compatible

section Encoded
variable {ι β : Type*} {f : ι → ℕ → β} {M : ι → Set ℕ}

/-- Each observable faithfully encodes a collection of divisibility tests. -/
def Encodes (f : ι → ℕ → β) (M : ι → Set ℕ) :=
  ∀ i x y, 0 < x → 0 < y → (f i x = f i y ↔ Same (M i) x y)

/-- All tests supplied by the chosen observables. -/
def tests (M : ι → Set ℕ) (I : Set ι) : Set ℕ := {d | ∃ i ∈ I, d ∈ M i}

theorem Encodes.same_iff (h : Encodes f M) (I : Set ι) (hx : 0 < x) (hy : 0 < y) :
    (∀ i ∈ I, f i x = f i y) ↔ Same (tests M I) x y := by
  constructor
  · rintro he d ⟨i,hi,hd⟩
    exact (h i x y hx hy).mp (he i hi) d hd
  · exact fun he i hi => (h i x y hx hy).mpr fun d hd => he d ⟨i,hi,hd⟩

theorem Encodes.recover_iff (h : Encodes f M) (I : Set ι) (i : ι)
    (hi : ∀ d ∈ M i, 0 < d) :
    (∀ x y : ℕ, 0 < x → 0 < y → (∀ j ∈ I, f j x = f j y) → f i x = f i y) ↔
    ∀ d ∈ M i, projection (tests M I) d = d := by
  constructor
  · intro hr d hd
    apply (recover_dvd_iff _ (hi d hd)).mp
    intro x y hx hy he
    exact (h _ x y hx hy).mp (hr _ _ hx hy ((h.same_iff I hx hy).mpr he)) d hd
  · intro ht x y hx hy he
    apply (h i x y hx hy).mpr
    intro d hd
    exact (recover_dvd_iff _ (hi d hd)).mpr (ht d hd) _ _ hx hy ((h.same_iff I hx hy).mp he)

end Encoded

end Minimax.Hull
