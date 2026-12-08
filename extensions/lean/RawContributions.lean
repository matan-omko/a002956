import DivisorAbsorb
import DivisorEstimate

/-!
# An arithmetic envelope from one quantitative row estimate

The constants are fixed once. In particular no asymptotic estimates
uniform in a moving choice of window are assumed.
-/
noncomputable section
namespace A002956.ArithmeticLaw
open Filter Real Finset

/-- Logarithmic error bounds on a fixed band, and exponential savings
outside it. The two inequalities on the endpoints guarantee the error
cannot exhaust the cost anywhere inside the band. -/
def RawRows (a : ℕ → ℕ → ℝ) : Prop := ∃ K G δ b : ℝ, 0 < K ∧ 0 < G ∧ 0 < δ ∧ 0 < b ∧
    δ * exp (8*K) ≤ 1 ∧ 4*K ≤ pole * G ∧ ∀ᶠ n : ℕ in atTop,
      ∀ g ∈ small n, 0 ≤ a n g ∧
      ((G ≤ (g:ℝ) ∧ (g:ℝ) ≤ δ * √(n:ℝ)) →
        exp (-cost n g - K * uncertainty n g) ≤ a n g ∧
        a n g ≤ exp (-cost n g + K * uncertainty n g)) ∧
      (((g:ℝ) < G ∨ δ * √(n:ℝ) < g) → a n g ≤ exp (-b * √(n:ℝ)))

def secondary (a : ℕ → ℕ → ℝ) (n : ℕ) : ℝ := ∑ g ∈ small n, a n g

structure RawContributions (r : ℕ → ℝ) (a : ℕ → ℕ → ℝ) : Prop where
  residual : ∃ ξ : ℝ, 0 < ξ ∧ ∀ᶠ n : ℕ in atTop,
    |r n - ∑ g ∈ small n, a n g| ≤ exp (-ξ * √(n:ℝ))
  rows : RawRows a

theorem RawContributions.contributions {r : ℕ → ℝ} {a : ℕ → ℕ → ℝ}
    (h : RawContributions r a) : Contributions r a := by
  refine ⟨h.residual, ?_⟩
  intro ε he _
  obtain ⟨K,G,δ,b,hK,hG,hδ,hb,hδ',hG',rows⟩ := h.rows
  let L := max G (3*K / (ε*pole))
  let u := min δ (1 / exp (6*K/ε))
  have hL : 0 < L := hG.trans_le (le_max_left _ _)
  have hu : 0 < u := lt_min hδ (by positivity)
  have hL' : 3*K ≤ ε*pole*L := (div_le_iff₀' (mul_pos he pole_pos)).mp (le_max_right _ _)
  have hu' : u * exp (6*K/ε) ≤ 1 := (le_div_iff₀ (exp_pos _)).mp (min_le_right _ _)
  obtain ⟨c,hc,edge⟩ := edge_cost hL hu
  have hwide := absorb_uncertainty hK (by norm_num : (0:ℝ) < 3/4) (G:=G) (δ:=δ)
    (by rw [show 6*K/((3:ℝ)/4) = 8*K by ring]; exact hδ') (by linarith only [hG'])
  refine ⟨L,u,min b (c/4),hL,hu,lt_min hb (by positivity),?_⟩
  filter_upwards [rows,hwide,absorb_uncertainty hK he hu' hL'] with n hrow hw ht
  intro g hg
  obtain ⟨hnonneg,hcentral,houter⟩ := hrow g hg
  refine ⟨hnonneg, ?_, ?_⟩
  · rintro ⟨hgL,hgu⟩
    have hgG := (le_max_left G _).trans hgL
    have hgδ := hgu.trans (mul_le_mul_of_nonneg_right (min_le_left δ _) (sqrt_nonneg _))
    obtain ⟨hl,hr⟩ := hcentral ⟨hgG,hgδ⟩
    have herr := ht g hg hgL hgu
    exact ⟨(exp_le_exp.mpr (by linarith only [herr])).trans hl,
      hr.trans (exp_le_exp.mpr (by linarith only [herr]))⟩
  · intro hedge
    have hs := sqrt_nonneg (n:ℝ)
    by_cases hmid : G ≤ (g:ℝ) ∧ (g:ℝ) ≤ δ * √(n:ℝ)
    · apply (hcentral hmid).2.trans
      apply exp_le_exp.mpr
      have hmul := mul_le_mul_of_nonneg_right (min_le_right b (c/4)) hs
      linarith only [hmul, edge n g hg hedge, hw g hg hmid.1 hmid.2]
    · have hbad : (g:ℝ) < G ∨ δ * √(n:ℝ) < g := by
        simpa only [not_and_or, not_le] using hmid
      exact (houter hbad).trans (exp_le_exp.mpr
        (mul_le_mul_of_nonneg_right (neg_le_neg (min_le_left _ _)) hs))

theorem RawContributions.envelope {r : ℕ → ℝ} {a : ℕ → ℕ → ℝ}
    (h : RawContributions r a) : Envelope atTop (fun n : ℕ => √(n:ℝ)) D r :=
  h.contributions.envelope

end A002956.ArithmeticLaw
