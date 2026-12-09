import TailDesign
import Degree
import CountingLaw

/-! # The exact tail minimax problem for the cyclic count

The candidate is an exact polynomial in the prescribed scales. Its
coefficients are arbitrary functions of fixed observations. No
unobserved input can enter through a free lower-order perturbation. -/
namespace A002956.Joint
noncomputable section
open Filter Minimax Minimax.A002956Result
open scoped Topology

abbrev observe (S : Finset ℕ) := Minimax.Arithmetic.dict.observe (S : Set ℕ)

/-- Signed error after s terms, scaled to degree s. -/
def Z (s n : ℕ) : ℝ := PolarEnvelope.X n ^ s * ArithmeticLaw.residual s n

theorem abs_Z (s n : ℕ) : |Z s n| = PolarEnvelope.scaledResidual s n := by
  rw [Z,abs_mul,abs_of_nonneg (show 0 ≤ PolarEnvelope.X n ^ s from
    pow_nonneg (Real.sqrt_nonneg _) _)]
  rfl

theorem Z_eq (s n : ℕ) :
    Z s n = FiberMinimax.topResidual scales (Power.C Minimax.A002956Result.rows) s Power.normalized n := by
  change PolarEnvelope.X n ^ s * ArithmeticLaw.residual s n =
    ArithmeticLaw.residual s n / Power.x n ^ s
  rw [ArithmeticLaw.x_inv,inv_pow,div_inv_eq_mul,mul_comm]

theorem Z_limit (s : ℕ) :
    Tendsto (fun n => Z s n - Power.C Minimax.A002956Result.rows s n) atTop (𝓝 0) := by
  simp_rw [Z_eq]
  exact FiberMinimax.topResidual_limit (separated s) (expansion s)

theorem C_periodic (s : ℕ) :
    ∃ q : ℕ, 0 < q ∧ Function.Periodic (Power.C Minimax.A002956Result.rows s) q :=
  triangular.periodic s

theorem Z_bounded (s : ℕ) : ∃ B : ℝ, ∀ n, |Z s n| ≤ B := by
  obtain ⟨q,hq,hc⟩ := C_periodic s
  exact FiberMinimax.bounded_by_periodic hq hc (Z_limit s)

theorem observe_periodic {S : Finset ℕ} (h0 : 0 ∉ S) :
    ∃ p : ℕ, 0 < p ∧ Function.Periodic (observe S) p :=
  Minimax.Arithmetic.dict.observe_periodic S.finite_toSet h0

theorem profile_returns {S : Finset ℕ} (h0 : 0 ∉ S) (s : ℕ) :
    _root_.Joint.Returns (observe S) (Power.C Minimax.A002956Result.rows s) := by
  obtain ⟨p,hp,hw⟩ := observe_periodic h0
  obtain ⟨q,hq,hc⟩ := C_periodic s
  exact _root_.Joint.periodic_returns hp hq hw hc

/-- Uniform scaled error at most r on the integers n ≥ N for an exact
degree-at-most-s polynomial with coefficients read from S. -/
def tail (S : Finset ℕ) (s N : ℕ) (r : ℝ) : Prop :=
  FiberMinimax.PolynomialBound (observe S) scales s Power.normalized (Set.Ici N) r

private theorem scale_ne {s N : ℕ} (hN : 0 < N) : ∀ n ≥ N, scales s n ≠ 0 := by
  intro n h
  have hp : 0 < n := hN.trans_le h
  change (Power.x n)^s ≠ 0
  unfold Power.x
  positivity

private theorem top_eq (s : ℕ) :
    FiberMinimax.topResidual scales (Power.C Minimax.A002956Result.rows) s Power.normalized = Z s :=
  funext fun n => (Z_eq s n).symm

theorem tail_iff {S : Finset ℕ} {s N : ℕ} {r : ℝ} (h0 : 0 ∉ S) (hN : 0 < N) :
    tail S s N r ↔ Design.Covers s S ∧ _root_.Joint.Fits (observe S) (Z s) N r := by
  have h := (triangular.sameInfo s).reduction (r := r) (separated s) (expansion s)
    (C_periodic s) (scale_ne hN) h0
  rw [top_eq] at h
  exact h

/-- The canonical radius needs no further optimization over designs. -/
def E (s N : ℕ) :=
  _root_.Joint.radius (observe (Design.design s)) (Z s) N

theorem exact_minimax (s : ℕ) {N : ℕ} (hN : 0 < N) :
    IsLeast {r | ∃ S : Finset ℕ, 0 ∉ S ∧ S.card ≤ Design.cost s ∧ tail S s N r} (E s N) := by
  have h := (triangular.sameInfo s).exact_design (separated s) (expansion s)
    (C_periodic s) (scale_ne hN)
  rw [top_eq] at h
  exact h

theorem finite_budget_iff (s b : ℕ) {N : ℕ} (hN : 0 < N) :
    (∃ r, ∃ S : Finset ℕ, 0 ∉ S ∧ S.card ≤ b ∧ tail S s N r) ↔ Design.cost s ≤ b :=
  (triangular.sameInfo s).finite_budget_iff (separated s) (expansion s)
    (C_periodic s) (scale_ne hN)

theorem budget_minimax (b : ℕ) {N : ℕ} (hN : 0 < N) :
    IsLeast {r | ∃ S : Finset ℕ, 0 ∉ S ∧ S.card ≤ b ∧ tail S (degree b) N r}
      (E (degree b) N) := by
  have h := exact_minimax (degree b) hN
  rw [(degree_spec b).1] at h
  exact h

theorem feasible_degree_iff (s b : ℕ) {N : ℕ} (hN : 0 < N) :
    (∃ r, ∃ S : Finset ℕ, 0 ∉ S ∧ S.card ≤ b ∧ tail S s N r) ↔ s ≤ degree b :=
  (finite_budget_iff s b hN).trans le_degree_iff.symm

end
end A002956.Joint
