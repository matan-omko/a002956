import RawContributions
import BalancedRate

/-! # The cost on a fixed band about the minimizing divisor -/
noncomputable section
namespace A002956.ArithmeticLaw
open Filter Real Finset PolarEnvelope.Balanced

theorem action_eq {n g : ℕ} (hn : 0 < n) (hg : 0 < g) :
    cost n g = PolarEnvelope.cost (√pole) n g + slope * g := by
  unfold cost PolarEnvelope.cost
  rw [sq_sqrt pole_pos.le, mul_div_assoc,
    Real.log_mul (by positivity) (by positivity)]
  unfold pole slope
  ring

private theorem factor_bound {n g : ℕ} {u v : ℝ}
    (hu : 0 < u) (hs : u*v = √(n:ℝ)) (hl : 2 * log v * u = v)
    (hlog : log v ≤ u) (hg : √pole * u ≤ (g:ℝ)) :
    √(n:ℝ) / (g:ℝ)^2 ≤ (2/pole) * u := by
  have hp := pole_pos
  have hsq : (√pole * u)^2 ≤ (g:ℝ)^2 := pow_le_pow_left₀ (by positivity) hg 2
  rw [mul_pow, sq_sqrt hp.le] at hsq
  have hgp : 0 < (g:ℝ) := (mul_pos (sqrt_pos.mpr hp) hu).trans_le hg
  apply (div_le_iff₀ (by positivity : (0:ℝ) < (g:ℝ)^2)).mpr
  calc
    _ = u * (2 * log v * u) := by rw [hl,hs]
    _ ≤ u * (2 * u * u) := by gcongr
    _ = 2 / pole * u * (pole * u^2) := by field_simp; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hsq (by positivity)

def bandConstant (K : ℝ) : ℝ :=
  slope * (3 * √pole) + K * (3 * √pole + 4 + 2 / pole)

theorem bandConstant_pos {K : ℝ} (hk : 0 < K) : 0 < bandConstant K := by
  have := slope_pos
  have := pole_pos
  unfold bandConstant
  positivity

theorem point_bound {n g : ℕ} {u v K : ℝ}
    (hn : 0 < n) (hu : 0 < u) (hs : u*v = √(n:ℝ)) (hl : 2 * log v * u = v)
    (hv : log v ≤ u) (hlog : log (n:ℝ) ≤ 4*u) (hk : 0 < K)
    (hg : √pole * u ≤ (g:ℝ)) (hgu : (g:ℝ) ≤ 3 * √pole * u) :
    cost n g + K * uncertainty n g ≤ PolarEnvelope.cost (√pole) n g + bandConstant K * u := by
  have hgp : 0 < (g:ℝ) := (mul_pos (sqrt_pos.mpr pole_pos) hu).trans_le hg
  have hgt : 0 < g := by exact_mod_cast hgp
  rw [action_eq hn hgt]
  have herr : uncertainty n g ≤ (3*√pole + 4 + 2 / pole) * u := by
    unfold uncertainty
    linarith only [factor_bound hu hs hl hv hg, hlog,hgu]
  unfold bandConstant
  linarith only [mul_le_mul_of_nonneg_left herr hk.le, mul_le_mul_of_nonneg_left hgu slope_pos.le]

theorem scale_identity {v : ℝ} (hv : 1 < v) : 2 * log v * U v = v := by
  have hp := Real.log_pos hv
  unfold U
  field_simp

end A002956.ArithmeticLaw
