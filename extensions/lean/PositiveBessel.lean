import PositiveStencil

/-! # Positive series at every real saddle

The factor outside the power series uses Γ(ν+1), and rise ν k is
Γ(ν+k+1)/Γ(ν+1). This is the defining expansion of the modified
Bessel I kernel in the coordinate t = v−g/24.
-/

namespace A002956.PositiveStencil
noncomputable section
open Real

def rise (ν : ℝ) : ℕ → ℝ
  | 0 => 1
  | k+1 => rise ν k * (ν+k+1)

theorem rise_one {ν : ℝ} (hv : 0 ≤ ν) (k : ℕ) : 1 ≤ rise ν k := by
  induction k with
  | zero => exact le_rfl
  | succ k ih =>
    rw [rise]
    exact ih.trans (le_mul_of_one_le_right (by linarith) (by linarith [Nat.cast_nonneg (α:=ℝ) k]))

def coeff (ν d : ℝ) (k : ℕ) := d^k / ((k.factorial:ℝ) * rise ν k)

theorem coeff_nonneg {ν d : ℝ} (hv : 0 ≤ ν) (hd : 0 ≤ d) (k : ℕ) :
    0 ≤ coeff ν d k := by
  have hr : 0 < rise ν k := lt_of_lt_of_le zero_lt_one (rise_one hv k)
  unfold coeff
  positivity

theorem coeff_summable {ν d : ℝ} (hv : 0 ≤ ν) (hd : 0 ≤ d) (x : ℝ) (hx : 0 ≤ x) :
    Summable (fun k => coeff ν d k * x^k) := by
  refine Summable.of_nonneg_of_le (fun k => mul_nonneg (coeff_nonneg hv hd k)
    (pow_nonneg hx k)) ?_ (Real.summable_pow_div_factorial (d*x))
  intro k
  dsimp only [coeff]
  rw [div_mul_eq_mul_div, mul_pow]
  exact div_le_div_of_nonneg_left (by positivity) (by positivity)
    (le_mul_of_one_le_right (by positivity) (rise_one hv k))

def kernel (ν d : ℝ) (x : ℝ) := ∑' k, coeff ν d k * x^k

theorem kernel_positive {ν d : ℝ} (hv : 0 ≤ ν) (hd : 0 ≤ d) :
    positive (kernel ν d) :=
  positive_series _ (coeff_nonneg hv hd) (coeff_summable hv hd)

theorem kernel_ge_one {ν d x : ℝ} (hv : 0 ≤ ν) (hd : 0 ≤ d) (hx : 0 ≤ x) :
    1 ≤ kernel ν d x := by
  have h := (coeff_summable hv hd x hx).le_tsum 0
    (fun k _ => mul_nonneg (coeff_nonneg hv hd k) (pow_nonneg hx k))
  simpa [coeff,rise,kernel] using h

def order (g : ℕ) : ℝ := 1 + (g:ℝ)/2
def mass (g j : ℕ) : ℝ := (g:ℝ)/24-j
def base (g j : ℕ) : ℝ := 4 * π^2 * mass g j

def scale (g j p : ℕ) : ℝ :=
  2 * π * p * (2 * π * mass g j)^(order g) / Real.Gamma (order g+1)

def bessel (g j p : ℕ) (x : ℝ) : ℝ :=
  scale g j p * kernel (order g) (base g j) x

theorem mass_pos {g j : ℕ} (hj : 24*j < g) : 0 < mass g j := by
  have h : 24*(j:ℝ) < g := by exact_mod_cast hj
  unfold mass
  linarith

theorem scale_pos {g j p : ℕ} (hj : 24*j < g) (hp : 0 < p) : 0 < scale g j p := by
  have hg := mass_pos hj
  have hv : 0 < order g := by unfold order; positivity
  have hG := Real.Gamma_pos_of_pos (show 0 < order g + 1 by positivity)
  unfold scale
  positivity

theorem bessel_positive {g j : ℕ} (hj : 24*j < g) (p : ℕ) : positive (bessel g j p) := by
  have hg := mass_pos hj
  have hd : 0 ≤ base g j := by unfold base; positivity
  have hv : 0 ≤ order g := by unfold order; positivity
  have hs : 0 ≤ scale g j p := by
    by_cases hp : 0 < p
    · exact (scale_pos hj hp).le
    simp [scale, show p=0 by omega]
  intro s x hx
  unfold bessel
  rw [mixed_mul s (scale g j p) (kernel (order g) (base g j))]
  exact mul_nonneg hs (kernel_positive hv hd s x hx)

theorem bessel_pos {g j p : ℕ} (hj : 24*j < g) (hp : 0 < p) {x : ℝ} (hx : 0 ≤ x) :
    0 < bessel g j p x := by
  have hg := mass_pos hj
  have hd : 0 ≤ base g j := by unfold base; positivity
  have hv : 0 ≤ order g := by unfold order; positivity
  exact mul_pos (scale_pos hj hp) (lt_of_lt_of_le zero_lt_one (kernel_ge_one hv hd hx))

end
end A002956.PositiveStencil
