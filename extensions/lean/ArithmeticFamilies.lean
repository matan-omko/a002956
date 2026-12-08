import CostGap
import FactorShape
import RawContributions

/-! Pointwise laws for an expansion with a correction independent of depth.
Everything up to the specialization to the actual counting function is
independent of the coefficient construction. -/
namespace A002956.ArithmeticLaw
noncomputable section
open Real Filter
open scoped Topology

def R (n : ℕ) := √(n:ℝ)
theorem R_top : Tendsto R atTop atTop := by
  apply tendsto_atTop.2
  intro b
  exact (tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (b^2))).mono fun _ h => le_sqrt_of_sq_le h

/-- Uniformity along arbitrary families permits mixtures and subsequences.
Shape K includes bounded inputs for the convenience of the exact predicate. -/
def FamilyLaw (r : ℕ → ℝ) : Prop :=
  ∀ {α : Type} {l : Filter α} {u : α → ℕ}, Tendsto u l atTop →
    ((∃ c K : ℝ, 0 < c ∧ 0 < K ∧ ∀ᶠ i in l, |r (u i)| ≤ K * exp (-c * R (u i))) ↔
       (∃ B : ℕ, 0 < B ∧ ∀ᶠ i in l, Shape B (u i))) ∧
    (Tendsto (fun i => D (u i) / R (u i)) l (𝓝 0) ↔
      ∀ B : ℕ, 0 < B → ∀ᶠ i in l, ¬ Gap B (u i)) ∧
    (Tendsto (fun i => D (u i) / R (u i)) l (𝓝 0) →
      (∀ᶠ i in l, 0 < r (u i)) ∧
      Tendsto (fun i => log (r (u i)) / D (u i)) l (𝓝 (-1)))

theorem families {r : ℕ → ℝ} (h : Envelope atTop R D r) : FamilyLaw r := by
  intro α l u hu
  have hp := hu.eventually (eventually_gt_atTop 0)
  have e := h.comp hu
  have hr := R_top.comp hu
  refine ⟨(e.exp_bound_iff hr).trans ((gap_cost_iff hp).symm.trans (gap_iff_shape hp)),
    escape_iff hp, ?_⟩
  exact e.log_law hr (D_tendsto.comp hu)

/-- A positive proportion of √n, below a sufficiently small upper threshold.
The depth is allowed to vary throughout this interval. -/
def DeepEnough (C : ℝ) (m : ℕ → ℕ) : Prop :=
  ∃ b : ℝ, 0 < b ∧ ∀ᶠ n : ℕ in atTop,
    b * R n ≤ m n ∧ 4*C^2 * (m n:ℝ) ≤ R n

theorem floor_depth {C ε : ℝ} (he : 0 < ε) (he' : 4*C^2 * ε ≤ 1) :
    DeepEnough C (fun n => ⌊ε * R n⌋₊) := by
  refine ⟨ε/2, half_pos he, ?_⟩
  filter_upwards [R_top.eventually (eventually_ge_atTop (2/ε))] with n hn
  have hp : 0 ≤ R n := Real.sqrt_nonneg _
  have ht := (div_le_iff₀ he).mp hn
  constructor
  · linarith [Nat.lt_floor_add_one (ε * R n)]
  · calc
      _ ≤ 4*C^2 * (ε * R n) := by gcongr; exact Nat.floor_le (by positivity)
      _ ≤ R n := by nlinarith [mul_le_mul_of_nonneg_right he' hp]

theorem DeepEnough.positive {C : ℝ} {m : ℕ → ℕ} (h : DeepEnough C m) :
    ∀ᶠ n : ℕ in atTop, 0 < m n := by
  obtain ⟨b,hb,hh⟩ := h
  filter_upwards [hh,R_top.eventually (eventually_gt_atTop 0)] with n hn hp
  exact_mod_cast (mul_pos hb hp).trans_le hn.1

/-- The only asymptotic assumptions are local estimates for the positive
rows and an error estimate for the approximation after adding those rows. -/
structure Corrected (r : ℕ → ℕ → ℝ) (a : ℕ → ℕ → ℝ) (C : ℝ) : Prop where
  nonneg : 0 ≤ C
  rows : RawRows a
  error : ∀ m n : ℕ, 0 < m → 0 < n →
    |r m n - secondary a n| ≤ (C * √((m:ℝ) / R n))^m

theorem Corrected.envelope {r a : ℕ → ℕ → ℝ} {C : ℝ} {m : ℕ → ℕ}
    (h : Corrected r a C) (hm : DeepEnough C m) :
    Envelope atTop R D (fun n => r (m n) n) := by
  have hmp := hm.positive
  obtain ⟨b,hb,hu⟩ := hm
  refine RawContributions.envelope (a := a) ⟨⟨log 2 * b,
    mul_pos (log_pos (by norm_num)) hb, ?_⟩, h.rows⟩
  filter_upwards [eventually_gt_atTop 0,hu,hmp] with n hn hd hp
  exact (h.error _ _ hp hn).trans (power_at_depth
    (show 0 < R n by unfold R; positivity) h.nonneg hd.1 hd.2)

end
end A002956.ArithmeticLaw
