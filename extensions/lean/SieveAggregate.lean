import RetainedTransfer
import CharacterAverage
import Benefit
import SieveBound

namespace A002956.GeometricSieve
open Filter Real Asymptotics Finset Elementary Descent Correction SieveRates Balance ColorSieve
open Euler LiftedParts
noncomputable section

theorem congruence_estimate : CongruenceEstimate := by
  let δ : ℝ := 1/1000000
  have hd : 0<δ := by unfold δ; norm_num
  refine ⟨δ,1/20000,hd,by norm_num,?_⟩
  filter_upwards [profile_estimate hd,power_gap (by norm_num : (1/2:ℝ)<1) (3*δ)]
    with n hp hw
  intro g q b hg hn hmem
  subst n
  rw [←sqrt_eq_rpow,rpow_one] at hw
  have hroom : 3*(1+b) ≤ q := by
    apply Nat.le_of_mul_le_mul_left _ hg
    have : (g:ℝ)*(3*(1+b)) ≤ ↑(g*q) := by linarith
    exact_mod_cast this
  have hq : 0<q := by omega
  have room : 2*b<q := by omega
  letI : Finite (Pool g b q) := finite_pool hg hq b
  letI := Fintype.ofFinite (Pool g b q)
  have hz := zpos (g*q)
  refine character_average hg room (by positivity) ?_
  intro ζ hζ hζ' hu
  have ht := t_pos (Nat.mul_pos hg hq) hg
  obtain ⟨hr,hs⟩ := radius_mem (Nat.mul_pos hg hq) hg
  have hx := character_bound hg room hr hs hζ hζ' hu
  have hde := benefit_lower hg hq hmem
  have he := hp g b hg hmem
  let n := g*q
  let X := radius n g
  let B := benefit g q b X
  let M := (Nat.card (Profile g b):ℝ)
  have hprod : productAt g q (t n g)/X^(q+b) ≤ Z n * exp ((b:ℝ)*t n g) := by
    apply (product_bound hg hq _).trans
    apply mul_le_mul_of_nonneg_left _ hz.le
    apply exp_le_exp.mpr
    rw [Nat.cast_add,add_sub_cancel_left]
    have hl := log_nonneg (show 1≤1+2/t n g by
      have hi : 0<t n g := ht
      exact le_add_of_nonneg_right (by positivity))
    exact sub_le_self _ (by change 0 ≤ (g:ℝ)*(1/2*log (1+2/t n g)); positivity)
  apply ((le_div_iff₀ (pow_pos hr (q+b))).mpr hx).trans
  calc
    _ = M * (productAt g q (t n g)/X^(q+b)) * exp (-B) := by
      change M * productAt g q (t n g) * exp (-B) / X^(q+b) = _
      ring
    _ ≤ M * (Z n * exp ((b:ℝ)*t n g)) * exp (-B) := by
      have hM : 0 ≤ M := Nat.cast_nonneg _
      gcongr
    _ = Z n * ((M * exp ((b:ℝ)*t n g)) * exp (-B)) := by ring
    _ ≤ Z n * (exp (4*δ*√n) * exp (-B)) := by
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right he (exp_pos _).le) hz.le
    _ ≤ (1+n:ℝ)*Z n * exp (-(1/20000*√n)) := by
      rw [←exp_add]
      have hZ : 0 < Z n := hz
      apply mul_le_mul (le_mul_of_one_le_left hZ.le (by simp)) _
        (exp_pos _).le (by positivity)
      apply exp_le_exp.mpr
      change √(n:ℝ)/10000 ≤ B at hde
      unfold δ
      linarith [sqrt_nonneg (n:ℝ)]

/-- Complete signed partition window, with exponentially small remainder. -/
theorem retained_to_W :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ → ∃ η : ℝ, 0<η ∧
      (fun n : ℕ => (retained ⌊δ * √(n:ℝ)⌋₊ n :ℝ) - Leading.main n * W ⌊δ * √(n:ℝ)⌋₊ n)
        =O[atTop] (fun n : ℕ => Z n * exp (-(η*√n))) :=
  retained_transfer congruence_estimate

end
end A002956.GeometricSieve
