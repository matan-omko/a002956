import ConcreteRows
import PrincipalExponential
import FullExponential

/-! # Unconditional growing-order results for the count of cyclic atoms

The three independent estimates apply at every sufficiently small
positive proportion of the square root. Their common depth need not
be chosen in advance. Theorems below have no analytic premises. -/
namespace A002956.ArithmeticLaw
noncomputable section
open Filter Real PolarEnvelope
open scoped Topology

theorem analytic_inputs_uniform :
    ∃ δ₀ K : ℝ, 0 < δ₀ ∧ 0 < K ∧ ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ →
      AnalyticInputs (fun n => ⌊δ * R n⌋₊) K := by
  obtain ⟨u,hu,hfull⟩ := Correction.full_exponential
  obtain ⟨v,hv,hmain⟩ := Correction.principal_exponential
  obtain ⟨w,K,hw,hK,hrows⟩ := Correction.secondary_estimates
  have hc : 0 < coefD := by unfold coefD; positivity
  refine ⟨min (min u v) (min w (1/(4*coefD^2))),K,by positivity,hK,fun δ hd hδ => ?_⟩
  obtain ⟨h₁,h₂⟩ := le_min_iff.mp hδ
  obtain ⟨hu',hv'⟩ := le_min_iff.mp h₁
  obtain ⟨hw',hc'⟩ := le_min_iff.mp h₂
  obtain ⟨x,hx,hf⟩ := hfull δ hd hu'
  obtain ⟨y,hy,hm⟩ := hmain δ hd hv'
  obtain ⟨b,hb,ht⟩ := floor_depth (C:=coefD) hd ((le_div_iff₀' (by positivity)).mp hc')
  refine ⟨hK.le,b,min x y,hb,lt_min hx hy,?_⟩
  filter_upwards [ht,hf,hm,hrows] with n hs hf' hm' hr
  have hrn : 0 ≤ R n := sqrt_nonneg _
  have hrow := hr ⌊δ*R n⌋₊ ((Nat.floor_le (by positivity)).trans
    (mul_le_mul_of_nonneg_right hw' hrn))
  exact ⟨hs.1,hrow.1,hs.2,
    hf'.trans (exp_monotone (mul_le_mul_of_nonneg_right (neg_le_neg (min_le_left x y)) hrn)),
    hm'.trans (exp_monotone (mul_le_mul_of_nonneg_right (neg_le_neg (min_le_right x y)) hrn)),
    hrow.2⟩

/-- The previously missing existential theorem. -/
theorem analytic_inputs_exist :
    ∃ (t : ℕ → ℕ) (K : ℝ), AnalyticInputs t K := by
  obtain ⟨δ,K,hδ,_,h⟩ := analytic_inputs_uniform
  exact ⟨_,K,h δ hδ le_rfl⟩

/-- A single correction at a fixed proportional depth works at all
positive orders. The constants and the reference depth are uniform. -/
theorem corrected_expansion :
    ∃ δ K C : ℝ, 0 < δ ∧ 0 < K ∧ 0 < C ∧
      FineRows (rowsAt (fun n => ⌊δ*R n⌋₊)) K ∧
      Corrected residual (rowsAt (fun n => ⌊δ*R n⌋₊)) C := by
  obtain ⟨δ,K,hδ,hK,h⟩ := analytic_inputs_uniform
  have he := h δ hδ le_rfl
  obtain ⟨C,hC,hcorr⟩ := he.corrected
  exact ⟨δ,K,C,hδ,hK,hC,he.fine,hcorr⟩

/-- Sharp worst-case type, with the supremum over the actual counting
errors. No uniform upper or single-divisor lower estimate is assumed. -/
theorem sharp_uniform_type :
    (∀ᶠ m in atTop, BddAbove (Set.range (scaledResidual m))) ∧
    Tendsto (fun m : ℕ => √(log (m:ℝ)) / m * (maxError scaledResidual m) ^ ((m:ℝ)⁻¹))
      atTop (𝓝 (1 / (exp 1 * √(48*(π/√6))))) := by
  obtain ⟨t,K,h⟩ := analytic_inputs_exist
  exact (from_anchor h).2

/-- The admissible depths may depend on the integer. -/
def Proportional (u : ℝ) (m : ℕ → ℕ) : Prop :=
  ∃ b : ℝ, 0 < b ∧ ∀ᶠ n in atTop, b*R n ≤ m n ∧ (m n:ℝ) ≤ u*R n

theorem Proportional.deep {u C : ℝ} {m : ℕ → ℕ} (hm : Proportional u m)
    (hc : 4*C^2*u ≤ 1) : DeepEnough C m := by
  obtain ⟨b,hb,h⟩ := hm
  refine ⟨b,hb,?_⟩
  filter_upwards [h] with n hn
  refine ⟨hn.1,(mul_le_mul_of_nonneg_left hn.2 (by positivity : 0 ≤ 4*C^2)).trans ?_⟩
  rw [← mul_assoc]
  exact mul_le_of_le_one_left (sqrt_nonneg _) hc

theorem arithmetic_error_law :
    ∃ u K : ℝ, 0 < u ∧ 0 < K ∧ ∀ m : ℕ → ℕ, Proportional u m →
      FamilyLaw (fun n => residual (m n) n) ∧ Effective (fun n => residual (m n) n) K := by
  obtain ⟨_,K,C,_,hK,hC,ha,h⟩ := corrected_expansion
  exact ⟨1/(4*C^2),K,by positivity,hK,fun _ hm =>
    application h ha (hm.deep (by field_simp))⟩

theorem elementary_error_law {B : ℕ} (hB : 0 < B) :
    ∃ u K : ℝ, 0 < u ∧ 0 < K ∧ ∀ (m : ℕ → ℕ) (h : ℕ → ℕ → ℕ),
      Proportional u m → (∀ᶠ n in atTop,
        ∀ g, 0 < g → g ≤ m n → 0 < h n g ∧ g*h n g ≤ 3*(B*m n)) →
      FamilyLaw (elementResidual m h) ∧ Effective (elementResidual m h) K := by
  obtain ⟨_,K,C,_,hK,hC,ha,h⟩ := corrected_expansion
  let F := 6144*((exp 13*18)^B*(B:ℝ))
  have hp : 0 < F := by unfold F; positivity
  let u : ℝ := min (1/(4*C^2)) (min (1/(4*F^2)) (1/(32*(B:ℝ))))
  have hu : 0 < u := by unfold u; positivity
  have hu₁ : 4*C^2*u ≤ 1 := (le_div_iff₀' (by positivity)).mp (min_le_left _ _)
  have hu₂ : 4*F^2*u ≤ 1 := (le_div_iff₀' (by positivity)).mp
    ((min_le_right _ _).trans (min_le_left _ _))
  have hu₃ : 32*(B:ℝ)*u ≤ 1 := (le_div_iff₀' (by positivity)).mp
    ((min_le_right _ _).trans (min_le_right _ _))
  refine ⟨u,K,hu,hK,fun m mesh hm hh =>
    elementary_application h ha (hm.deep hu₁) hB (hm.deep hu₂) ?_⟩
  obtain ⟨_,_,hd⟩ := hm
  filter_upwards [hd,hh] with n hn hm'
  refine ⟨?_,hm'⟩
  rw [Nat.cast_mul,←mul_assoc]
  apply (mul_le_mul_of_nonneg_left hn.2 (by positivity : 0 ≤ 32*(B:ℝ))).trans
  rw [←mul_assoc]
  exact mul_le_of_le_one_left (sqrt_nonneg _) hu₃

end
end A002956.ArithmeticLaw
