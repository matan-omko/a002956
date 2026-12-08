import SievePhase
import Mathlib.Data.Real.Pi.Bounds

/-! # A whole interval of frequencies exhibits uniform Fourier cancellation -/
open Real Finset
noncomputable section
namespace A002956.ColorSieve
open LiftedParts
variable {g q b L : ℕ}

private theorem weight_lower {u : ℝ} (h₁ : 1/16 ≤ u) (h₂ : u ≤ 1/2) :
    (1:ℝ)/68 ≤ (1-exp (-u))*exp (-u)/2 := by
  have hl : 1/2 ≤ exp (-u) := by linarith [add_one_le_exp (-u)]
  have hu : exp (-u) ≤ 16/17 := by
    rw [exp_neg,inv_le_iff_one_le_mul₀ (exp_pos _)]
    linarith [add_one_le_exp u]
  have h := mul_le_mul (by linarith : 1/17 ≤ 1-exp (-u)) hl (by norm_num)
    (by linarith : 0 ≤ 1-exp (-u))
  linarith

private theorem band_bound (hg : 0<g) (hq : 0<q) (hb : b ≤ L) (hw : 4*L ≤ q)
    (hL : √(↑(g*q):ℝ)/16 ≤ (g:ℝ)*L) (hU : (g:ℝ)*L ≤ √(↑(g*q):ℝ)/8) :
    (g:ℝ)*L/68 ≤ benefit g q b (Euler.radius (g*q) g) := by
  let r := Euler.radius (g*q) g
  let f := fun j : ℕ => if L < j ∧ j ≤ 2*L then (1:ℝ)/68 else 0
  have hs : ∑ j ∈ range q, f (j+1) = (L:ℝ)/68 := by
    have h : (range q).filter (fun j => L < j+1 ∧ j+1 ≤ 2*L) = Ico L (2*L) := by
      ext j
      simp only [mem_filter,mem_range,mem_Ico]
      omega
    unfold f
    rw [← sum_filter,h,sum_const,Nat.card_Ico,show 2*L-L=L by omega,nsmul_eq_mul]
    ring
  have he (i : Fin (g*q)) (hi : L < size q i ∧ size q i ≤ 2*L) :
      High q b i := by
    have h := Nat.mod_lt i.val hq
    unfold High
    rw [rep_eq_centered]
    unfold size at hi
    split_ifs at hi ⊢ <;> omega
  have hw' (j : ℕ) (hi : L < j ∧ j ≤ 2*L) :
      (1:ℝ)/68 ≤ (1-r^j)*r^j/2 := by
    have hc : 1 ≤ Elementary.c/2 ∧ Elementary.c/2 ≤ 2 := by
      have hs : 4 ≤ √24 := Real.le_sqrt_of_sq_le (by norm_num)
      have hs' : √24 ≤ 5 := Real.sqrt_le_iff.mpr ⟨by norm_num,by norm_num⟩
      unfold Elementary.c
      constructor <;> nlinarith [Real.pi_gt_three,Real.pi_le_four,Real.pi_pos]
    have hlo : (g:ℝ)*L ≤ (g:ℝ)*j := by gcongr; exact hi.1.le
    have hhi : (g:ℝ)*j ≤ (g:ℝ)*(2*L) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact_mod_cast hi.2
    have hl := mul_le_mul_of_nonneg_right hc.1 (by positivity : 0 ≤ (g:ℝ)*j)
    have hu := mul_le_mul_of_nonneg_right hc.2 (by positivity : 0 ≤ (g:ℝ)*j)
    unfold r Euler.radius
    rw [← Real.exp_nat_mul,mul_neg]
    apply weight_lower
    · rw [Euler.t,← mul_div_assoc,le_div_iff₀ (by positivity)]
      linarith
    · rw [Euler.t,← mul_div_assoc,div_le_iff₀ (by positivity)]
      linarith
  have hsum := Euler.sum_types (g:=g) hq f
  rw [hs,← mul_div_assoc] at hsum
  rw [← hsum,benefit,restricted (fun i : Fin (g*q) => (1-r^(size q i))*r^(size q i)/2)]
  apply sum_le_sum
  intro i _
  unfold f
  split_ifs with hi hh
  · exact hw' _ hi
  · exact (hh (he i hi)).elim
  · have hr := Euler.radius_mem (Nat.mul_pos hg hq) hg
    have hr' : 0 ≤ r := hr.1.le
    have : 0 ≤ 1-r^(size q i) := sub_nonneg.mpr (pow_le_one₀ hr' hr.2.le)
    positivity
  · exact le_rfl

theorem benefit_lower (hg : 0<g) (hq : 0<q)
    (hw : (g:ℝ)*(1+b) ≤ (1/1000000)*√(↑(g*q):ℝ)) :
    √(↑(g*q):ℝ)/10000 ≤ benefit g q b (Euler.radius (g*q) g) := by
  let R := √(↑(g*q):ℝ)
  let L := ⌊R/(8*g)⌋₊
  have hp : 0 < (g:ℝ) := by positivity
  have hr : 1 ≤ R := one_le_sqrt.mpr (by exact_mod_cast Nat.mul_pos hg hq)
  have hr' : R ≤ (g:ℝ)*q := by
    have he : R^2 = (g:ℝ)*q := (sq_sqrt (by positivity : 0 ≤ (↑(g*q):ℝ))).trans (Nat.cast_mul _ _)
    nlinarith
  have hl := (div_lt_iff₀ (show 0 < 8*(g:ℝ) by positivity)).mp
    (Nat.lt_floor_add_one (R/(8*(g:ℝ))))
  have hu := (le_div_iff₀ (show 0 < 8*(g:ℝ) by positivity)).mp
    (Nat.floor_le (show 0 ≤ R/(8*(g:ℝ)) by positivity))
  change ((L:ℝ)+1)*(8*g) > R at hl
  change (L:ℝ)*(8*g) ≤ R at hu
  change (g:ℝ)*(1+b) ≤ (1/1000000)*R at hw
  have hL : R/16 ≤ (g:ℝ)*L := by linarith [show 0 ≤ (g:ℝ)*b by positivity]
  have hU : (g:ℝ)*L ≤ R/8 := by linarith
  have hb : b ≤ L := by
    have h : (b:ℝ) ≤ L := le_of_mul_le_mul_left (by linarith) hp
    exact_mod_cast h
  have hq' : 4*L ≤ q := by
    have h : 4*(L:ℝ) ≤ q := le_of_mul_le_mul_left (by linarith) hp
    exact_mod_cast h
  exact (show R/10000 ≤ (g:ℝ)*L/68 by linarith).trans (band_bound hg hq hb hq' hL hU)

end A002956.ColorSieve
