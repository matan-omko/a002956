import GeometricWindow
import WideRegular

namespace A002956.GeometricSieve
open Filter Real Asymptotics Finset Elementary Descent SieveRates Records
noncomputable section

/-- Polynomially many choices and totient weights consume at most half
of a fixed exponential saving. -/
theorem window_bound {δ σ : ℝ} (hd : 0<δ) (hs : 0<σ) :
    ∀ᶠ n : ℕ in atTop, ∀ F : ℕ → ℕ → ℝ,
      (∀ g ∈ n.divisors, ∀ b ∈ range (height δ n g),
        F g b ≤ (1+n:ℝ)*Z n*exp (-(σ*√n))) →
      (∑ g ∈ n.divisors, ((n/g).totient:ℝ) * ∑ b ∈ range (height δ n g), F g b)
        ≤ 2 * (Z n * exp (-(σ/2*√n))) := by
  filter_upwards [log_gap (by norm_num : (0:ℝ)<1/2) (by positivity : 0<σ/8),
    power_gap (by norm_num : (1/2:ℝ)<1) δ,eventually_gt_atTop (0:ℕ)] with n hl hw hn
  rw [← sqrt_eq_rpow] at hl
  rw [← sqrt_eq_rpow,rpow_one] at hw
  have hz := zpos n
  let E := (1+n:ℝ)*Z n*exp (-(σ*√n))
  have he : 0 ≤ E := by unfold E; positivity
  intro F hr
  have one (g : ℕ) (hg : g∈n.divisors) :
      ((n/g).totient:ℝ) * ∑ b ∈ range (height δ n g), F g b ≤ (n:ℝ)*(n*E) := by
    have hh : (height δ n g:ℝ) ≤ n :=
      (Nat.cast_le.mpr (Nat.div_le_self ⌊width δ n⌋₊ g)).trans
        ((Nat.floor_le (show 0 ≤ width δ n by unfold width; positivity)).trans hw)
    have htot : ((n/g).totient:ℝ) ≤ n :=
      by exact_mod_cast (Nat.totient_le _).trans (Nat.div_le_self n g)
    have hrow := sum_le_card_nsmul _ _ E (hr g hg)
    rw [card_range,nsmul_eq_mul] at hrow
    exact (mul_le_mul_of_nonneg_left (hrow.trans (mul_le_mul_of_nonneg_right hh he))
      (Nat.cast_nonneg _)).trans (mul_le_mul_of_nonneg_right htot (by positivity))
  have hsum := sum_le_card_nsmul _ _ _ one
  rw [nsmul_eq_mul] at hsum
  have hp : (n:ℝ)^4 ≤ exp (σ/2*√n) := by
    rw [← exp_log (by positivity : 0 < (n:ℝ)^4),Real.log_pow,exp_le_exp]
    norm_num
    linarith
  have hx : (1+n:ℝ) ≤ 2*n := by linarith [show (1:ℝ)≤n by exact_mod_cast hn]
  refine hsum.trans ((mul_le_mul_of_nonneg_right
    (show (n.divisors.card:ℝ)≤n by exact_mod_cast Nat.card_divisors_le_self n)
    (by positivity)).trans ?_)
  unfold E
  calc
    _ ≤ (n:ℝ)*(n*(n*(2*n*Z n*exp (-(σ*√n))))) := by gcongr
    _ = 2 * (Z n * ((n:ℝ)^4 * exp (-(σ*√n)))) := by ring
    _ ≤ 2 * (Z n * (exp (σ/2*√n) * exp (-(σ*√n)))) := by gcongr
    _ = _ := by rw [← exp_add,show σ/2*√(n:ℝ) + -(σ*√n) = -(σ/2*√n) by ring]

theorem sum_irregular {δ σ : ℝ} (hd : 0<δ) (hs : 0<σ) (h C : ℕ → ℕ → ℕ)
    (hr : ∀ᶠ n : ℕ in atTop, ∀ g q b : ℕ, 0<g → n=g*q → (g:ℝ)*(1+b) ≤ δ*√n →
      (Nat.card {a : Local (g*q) q b // ¬ Wide.Regular g q (h n g) (C n g) a.val.val}:ℝ)
        ≤ (1+n:ℝ) * Z n * exp (-(σ*√n))) :
    (fun n => (↑(∑ g ∈ n.divisors, (n/g).totient * ∑ b ∈ range (height δ n g),
      Nat.card {a : Local (g*(n/g)) (n/g) b //
        ¬ Wide.Regular g (n/g) (h n g) (C n g) a.val.val}):ℝ)) =O[atTop]
          (fun n : ℕ => Z n * exp (-(σ/2*√n))) := by
  refine isBigO_iff.mpr ⟨2,?_⟩
  filter_upwards [hr,window_bound hd hs] with n hrow hw
  have hz := zpos n
  rw [Real.norm_of_nonneg (by positivity),Real.norm_of_nonneg (by positivity)]
  push_cast
  apply hw
  intro g hg b hb
  have hp := Nat.pos_of_mem_divisors hg
  exact hrow g (n/g) b hp (Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hg)).symm
    ((mem_window hp).mp hb)

end
end A002956.GeometricSieve
