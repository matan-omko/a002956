import Tilt
import TiltDefs

/-! Moments concentrate on a band whose location is determined by the root limit.
Only suprema are used, so the underlying masses need not sum to a finite measure. -/
namespace Tilt
noncomputable section
open Real Filter
open scoped Topology

variable {x S : ℕ → ℝ} {m j i n : ℕ} {u v a b L : ℝ}

def mass (x S : ℕ → ℝ) (j n : ℕ) := x n ^ j * S n
def norm (m j : ℕ) (p : ℝ) := p ^ ((m:ℝ)⁻¹) * scale m ^ ((j:ℝ)/m)
def peak (x S : ℕ → ℝ) (m j : ℕ) := norm m j (moment x S j)
def height (x S : ℕ → ℝ) (m j n : ℕ) := norm m j (mass x S j n)

structure Law (x S : ℕ → ℝ) (L : ℝ) : Prop where
  hx : ∀ n, 0 ≤ x n
  hs : ∀ n, 0 ≤ S n
  mono : Monotone x
  hL : 0 < L
  bounded : ∀ᶠ j in atTop, BddAbove (Set.range (mass x S j))
  rate : Tendsto (fun m : ℕ => scale m * moment x S m ^ ((m:ℝ)⁻¹)) atTop (𝓝 L)

theorem Law.nn (h : Law x S L) (j n : ℕ) : 0 ≤ mass x S j n :=
  mul_nonneg (pow_nonneg (h.hx _) _) (h.hs _)

theorem norm_mono (hm : 1 < m) (j : ℕ) {p q : ℝ} (hp : 0 ≤ p) (hle : p ≤ q) :
    norm m j p ≤ norm m j q :=
  mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hp hle (by positivity))
    (Real.rpow_nonneg (scale_pos hm).le _)

theorem norm_nonneg (hm : 1 < m) (j : ℕ) {p : ℝ} (hp : 0 ≤ p) :
    0 ≤ norm m j p :=
  mul_nonneg (Real.rpow_nonneg hp _) (Real.rpow_nonneg (scale_pos hm).le _)

theorem norm_self (hm : 1 < m) (p : ℝ) :
    norm m m p = scale m * p ^ ((m:ℝ)⁻¹) := by
  have hm' : 0 < m := by omega
  rw [norm,div_self (by positivity : (m:ℝ) ≠ 0),Real.rpow_one,mul_comm]

theorem norm_sup_le {T : Set ℝ} (hm : 1 < m) (ht : T.Nonempty)
    {r : ℝ} (hr : 0 ≤ r) (hn : ∀ p ∈ T, 0 ≤ p) (h : ∀ p ∈ T, norm m j p ≤ r) :
    norm m j (sSup T) ≤ r := by
  have hp : 0 < scale m ^ ((j:ℝ) / m) := Real.rpow_pos_of_pos (scale_pos hm) _
  have hm' : 0 < m := by omega
  let d := r / scale m ^ ((j:ℝ)/m)
  have hd : 0 ≤ d := div_nonneg hr hp.le
  have hb : ∀ p ∈ T, p ≤ d^m := by
    intro p hpt
    have hle : p ^ ((m:ℝ)⁻¹) ≤ d := (le_div_iff₀ hp).2 (h p hpt)
    simpa [Real.rpow_inv_natCast_pow (hn _ hpt) hm'.ne'] using
      pow_le_pow_left₀ (Real.rpow_nonneg (hn _ hpt) _) hle m
  obtain ⟨p,hpt⟩ := ht
  have h0 : 0 ≤ sSup T := (hn p hpt).trans (le_csSup ⟨_,hb⟩ hpt)
  refine (norm_mono hm j h0 (csSup_le ⟨p,hpt⟩ hb)).trans ?_
  rw [norm,Real.pow_rpow_inv_natCast hd hm'.ne',show d = r / scale m ^ ((j:ℝ)/m) from rfl,
    div_mul_cancel₀ _ hp.ne']

theorem Law.le_peak (h : Law x S L) (hm : 1 < m)
    (hb : BddAbove (Set.range (mass x S j))) (n : ℕ) :
    height x S m j n ≤ peak x S m j :=
  norm_mono hm j (h.nn j n) (le_csSup hb ⟨n,rfl⟩)

theorem Law.height_eq (h : Law x S L) (hm : 1 < m) (j n : ℕ) :
    height x S m j n = S n ^ ((m:ℝ)⁻¹) * (scale m * x n) ^ ((j:ℝ)/m) := by
  have hx := h.hx n
  rw [height,norm,mass,Real.mul_rpow (pow_nonneg hx _) (h.hs _),
    Real.mul_rpow (scale_pos hm).le hx,div_eq_mul_inv,Real.rpow_natCast_mul hx]
  ring

theorem Law.compare (h : Law x S L) (hm : 1 < m) (hi : 0 < i)
    (hb : BddAbove (Set.range (mass x S j))) (hu : 0 < u)
    (hc : (j ≤ i ∧ scale m * x n ≤ u) ∨ (i ≤ j ∧ u ≤ scale m * x n)) :
    height x S m i n ≤ peak x S m j * u ^ ((i:ℝ)/m - (j:ℝ)/m) := by
  have hn := h.nn j n
  have hp := (norm_nonneg hm j hn).trans (h.le_peak hm hb n)
  have hy := mul_nonneg (scale_pos hm).le (h.hx n)
  rcases hy.eq_or_lt with he|hy
  · have hm' : 0 < m := by omega
    rw [h.height_eq hm,← he,Real.zero_rpow (by positivity : (i:ℝ) / m ≠ 0),mul_zero]
    exact mul_nonneg hp (by positivity)
  have hpow : (scale m * x n) ^ ((i:ℝ)/m - (j:ℝ)/m) ≤ u ^ ((i:ℝ)/m - (j:ℝ)/m) := by
    rcases hc with ⟨hle,he⟩|⟨hle,he⟩
    · exact Real.rpow_le_rpow hy.le he (sub_nonneg.mpr (div_le_div_of_nonneg_right
        (by exact_mod_cast hle) (by positivity)))
    · exact Real.rpow_le_rpow_of_nonpos hu he (sub_nonpos.mpr (div_le_div_of_nonneg_right
        (by exact_mod_cast hle) (by positivity)))
  calc
    _ = height x S m j n * (scale m * x n) ^ ((i:ℝ)/m - (j:ℝ)/m) := by
      rw [h.height_eq hm,h.height_eq hm,mul_assoc,← Real.rpow_add hy]
      ring_nf
    _ ≤ _ := mul_le_mul (h.le_peak hm hb n) hpow (by positivity) hp

theorem Law.pos (h : Law x S L) : ∀ᶠ m in atTop, 0 < moment x S m := by
  filter_upwards [h.bounded,h.rate.eventually_const_lt h.hL,eventually_gt_atTop 1] with m hb ht hm
  have hp : 0 ≤ moment x S m := (h.nn m 0).trans (le_csSup hb ⟨0,rfl⟩)
  refine hp.lt_of_ne fun he => ?_
  have hm' : 0 < m := by omega
  rw [← he, Real.zero_rpow (by positivity : (m:ℝ)⁻¹ ≠ 0),mul_zero] at ht
  exact lt_irrefl _ ht

theorem Law.peaks (h : Law x S L) (ha : 0 < a) :
    Tendsto (fun m => peak x S m (k a m)) atTop (𝓝 (profile L a)) :=
  tilted ha h.hL h.pos h.rate
end
end Tilt
