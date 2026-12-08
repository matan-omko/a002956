import CorrectionDefs
import CostRemainder

/-! Coordinates for a secondary polar saddle. -/
open Real
namespace A002956.Correction.Saddle
open PositiveStencil ArithmeticLaw
noncomputable section

def z := π / √6

theorem z_bounds : 1 ≤ z ∧ z ≤ 2 := by
  have h : 2 ≤ √6 ∧ √6 ≤ 3 := by
    rw [le_sqrt (by norm_num) (by norm_num), sqrt_le_iff]
    norm_num
  unfold z
  rw [le_div_iff₀ (by positivity), div_le_iff₀ (by positivity)]
  constructor <;> linarith [Real.pi_gt_three,Real.pi_lt_four]

theorem sqrt24 : √24 = 2 * √6 := by
  rw [← Real.sqrt_sq (show (0:ℝ) ≤ 2 by norm_num), ← Real.sqrt_mul (by positivity)]
  norm_num

theorem leading_radius (n : ℕ) : π * √(2*(n:ℝ)/3) = 2*z*√(n:ℝ) := by
  rw [show 2*(n:ℝ)/3 = 2^2 / 6 * n by ring, Real.sqrt_mul (by norm_num),
    Real.sqrt_div (by norm_num), Real.sqrt_sq (by norm_num)]
  unfold z
  ring

structure Frame (R g j s t : ℝ) : Prop where
  size : 25 ≤ g
  range : g ≤ R
  idx : 1 ≤ j
  spos : 0 < s
  tpos : 0 < t
  ss : s^2 = 1 - 24*j/g
  tt : t^2 = 1 - g^2/(24*R^2)
  gap : 1 ≤ g*s^2

theorem coordinates {n g j : ℕ} (hn : 0 < n) (hd : g ∣ n) (hg : (g:ℝ) ≤ √(n:ℝ))
    (hj : 0 < j) (hp : 24*j < g) :
    ∃ s t : ℝ, Frame √(n:ℝ) g j s t ∧ 0 < center n g 0 0 ∧
      (z*√(n:ℝ)*s*t)^2 = base g j * center n g 0 0 ∧
      2*π*PositiveStencil.mass g j / (z*√(n:ℝ)*s*t) = ((g:ℝ) / (√24*√(n:ℝ))) * (s/t) := by
  let R := √(n:ℝ)
  have hr : 0 < R := by unfold R; positivity
  have hg25 : (25:ℝ) ≤ g := by exact_mod_cast (show 25 ≤ g by omega)
  have hg0 : 0 < (g:ℝ) := by linarith
  have hgn : (g:ℝ) ≤ R := hg
  have hjr : (24:ℝ)*j + 1 ≤ g := by exact_mod_cast hp
  have hga : 0 < 1 - 24*(j:ℝ)/g := by
    rw [sub_pos, div_lt_iff₀ hg0]
    linarith
  have hgb : 0 < 1 - (g:ℝ)^2/(24*R^2) := by
    rw [sub_pos, div_lt_iff₀ (by positivity)]
    nlinarith [sq_le_sq₀ hg0.le hr.le |>.mpr hgn]
  let s := √(1 - 24*(j:ℝ)/g)
  let t := √(1 - (g:ℝ)^2/(24*R^2))
  have hs : 0 < s := Real.sqrt_pos.mpr hga
  have ht : 0 < t := Real.sqrt_pos.mpr hgb
  have hss : s^2 = 1 - 24*(j:ℝ)/g := Real.sq_sqrt hga.le
  have htt : t^2 = 1 - (g:ℝ)^2/(24*R^2) := Real.sq_sqrt hgb.le
  have hgap : 1 ≤ (g:ℝ)*s^2 := by
    rw [hss, mul_sub, mul_div_cancel₀ _ hg0.ne']
    linarith
  have hR : R^2 = (n:ℝ) := Real.sq_sqrt (by positivity)
  have hc : center n g 0 0 = R^2 / g * t^2 := by
    unfold center
    rw [Nat.cast_div hd hg0.ne', Nat.cast_zero, add_zero, sub_zero, htt, ← hR]
    field_simp
    ring
  have hm : PositiveStencil.mass g j = (g:ℝ) / 24 * s^2 := by
    unfold PositiveStencil.mass
    rw [hss]
    field_simp
    ring
  refine ⟨s,t,⟨hg25,hg,by exact_mod_cast hj,hs,ht,hss,htt,hgap⟩,by rw [hc]; positivity, ?_, ?_⟩
  · change (z*R*s*t)^2 = base g j * center n g 0 0
    unfold z base
    rw [hm,hc]
    simp only [mul_pow,div_pow,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 6)]
    field_simp
    ring
  · change 2*π*PositiveStencil.mass g j / (z*R*s*t) = ((g:ℝ) / (√24*R)) * (s/t)
    rw [hm,sqrt24]
    unfold z
    field_simp
    ring_nf
    rw [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 6)]
    ring

end
end A002956.Correction.Saddle
