import BesselReplacement
import A002956.Leading

/-! A single explicit bound for every shifted argument appearing in the
retained cap products. This comparison is uniform in the number of colors. -/
namespace A002956.ArcBessel
open Real Circle PositiveStencil Finset Elementary
noncomputable section

lemma absorb_poly {r : ℝ} (hr : 1000000 ≤ r) : 800*r^2 ≤ exp (r/1000) := by
  have hp : 0 ≤ r := by linarith
  have h6 : (100:ℝ)^6 ≤ (r/8000)^6 := by gcongr; linarith
  calc
    _ ≤ (100:ℝ)^6 * (r/8000)^2 := by nlinarith [sq_nonneg r]
    _ ≤ (r/8000)^6 * (r/8000)^2 := mul_le_mul_of_nonneg_right h6 (sq_nonneg _)
    _ = (r/8000)^8 := by ring
    _ ≤ (exp (r/8000))^8 := by
      gcongr
      linarith [Real.add_one_le_exp (r/8000)]
    _ = _ := by rw [← Real.exp_nat_mul]; congr 1; push_cast; ring

lemma shifted_range {m n g k : ℕ} (hg : 0 < g) (hl : g ≤ m)
    (hm : 1000000 * (m:ℝ) ≤ √(n:ℝ)) (hk : |(g:ℝ)*k - n| ≤ (m:ℝ)^2) :
    g ≤ k ∧ 2*Circle.c g ≤ X g k ∧ √(n:ℝ) ≤ X g k ∧
    X g k ≤ π*√(2*(n:ℝ)/3) + √(n:ℝ)/100000 := by
  have hp : 0 < (g:ℝ) := by exact_mod_cast hg
  have hgm : (g:ℝ) ≤ m := by exact_mod_cast hl
  have hgs : (g:ℝ)^2 ≤ (m:ℝ)^2 := by gcongr
  have hs : 1000000000000 * (m:ℝ)^2 ≤ n := by
    have h := sq_le_sq₀ (by positivity) (by positivity) |>.mpr hm
    rw [Real.sq_sqrt (by positivity)] at h
    linarith
  obtain ⟨hk1,hk2⟩ := abs_le.mp hk
  have hkg : g ≤ k := by
    suffices (g:ℝ) ≤ k by exact_mod_cast this
    apply le_of_mul_le_mul_left _ hp
    nlinarith
  have hlow : 4*√(n:ℝ) ≤ √((g:ℝ)*T g k) := by
    apply le_sqrt_of_sq_le
    rw [mul_pow,Real.sq_sqrt (by positivity),T]
    nlinarith
  have hhigh : √((g:ℝ)*T g k) ≤ 6*√(2*(n:ℝ)/3) + √(n:ℝ)/100000 := by
    rw [Real.sqrt_le_iff]
    refine ⟨by positivity,?_⟩
    rw [add_sq,mul_pow,Real.sq_sqrt (by positivity),div_pow,Real.sq_sqrt (by positivity),T]
    nlinarith [show 0 ≤ 2 * (6 * √(2*(n:ℝ)/3)) * (√(n:ℝ)/100000) by positivity]
  have hx : √(n:ℝ) ≤ X g k := by
    unfold X
    nlinarith [Real.two_le_pi, Real.sqrt_nonneg (n:ℝ),
      mul_le_mul_of_nonneg_left hlow Real.pi_pos.le]
  refine ⟨hkg,?_,hx,?_⟩
  · apply le_trans _ hx
    unfold Circle.c
    have he : π^2 ≤ 16 := by nlinarith [Real.pi_lt_four,Real.pi_pos]
    linarith [mul_le_mul_of_nonneg_right he hp.le]
  · unfold X
    linarith [mul_le_mul_of_nonneg_left hhigh Real.pi_pos.le,
      mul_le_mul_of_nonneg_right Real.pi_lt_four.le (sqrt_nonneg (n:ℝ))]

lemma shifted_bound {n g : ℕ} {x : ℝ} (hg : 0 < g)
    (hr : 1000000 * (g:ℝ) ≤ √(n:ℝ)) (hl : √(n:ℝ) ≤ x)
    (hu : x ≤ π*√(2*(n:ℝ)/3) + √(n:ℝ)/100000) :
    100 * 6^g * exp (polarDepth g + x - x/(35*π^2)) ≤
      Leading.main n * exp (-(1/10000)*√(n:ℝ)) := by
  have hg' : 1 ≤ (g:ℝ) := by exact_mod_cast hg
  have hr' : 1000000 ≤ √(n:ℝ) := by linarith
  have hn : 0 < n := by
    by_contra! h
    have : n = 0 := by omega
    norm_num [this] at hr'
  have ht : 1 ≤ (n.totient:ℝ) := by exact_mod_cast Nat.totient_pos.mpr hn
  have hx : √(n:ℝ)/560 ≤ x/(35*π^2) := by
    rw [div_le_div_iff₀ (by norm_num) (by positivity)]
    have he : 35*π^2 ≤ 560 := by nlinarith [Real.pi_lt_four,Real.pi_pos]
    linarith [mul_le_mul_of_nonneg_left he (sqrt_nonneg (n:ℝ))]
  have hd : (polarDepth g:ℝ) ≤ g := by
    exact_mod_cast (show polarDepth g ≤ g by unfold polarDepth;omega)
  have hb : 100*(4*√3*(n:ℝ)) ≤ exp (√(n:ℝ)/1000) := by
    apply le_trans _ (absorb_poly hr')
    rw [Real.sq_sqrt (by positivity)]
    have he : √3 ≤ 2 := by rw [Real.sqrt_le_iff];norm_num
    linarith [mul_le_mul_of_nonneg_right he (Nat.cast_nonneg (α:=ℝ) n)]
  have hp : (6:ℝ)^g ≤ exp ((g:ℝ)*6) := by
    rw [Real.exp_nat_mul]
    exact pow_le_pow_left₀ (by norm_num) (by linarith [Real.add_one_le_exp 6]) _
  rw [Leading.main,div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
  calc
    _ = 100*(4*√3*(n:ℝ)) * 6^g * exp (polarDepth g + x - x/(35*π^2)) := by ring
    _ ≤ exp (√(n:ℝ)/1000) * exp ((g:ℝ)*6) * exp (polarDepth g + x - x/(35*π^2)) :=
      mul_le_mul_of_nonneg_right (mul_le_mul hb hp (by positivity) (by positivity)) (by positivity)
    _ ≤ exp (π*√(2*(n:ℝ)/3)) * exp (-(1/10000)*√(n:ℝ)) := by
      rw [← exp_add,← exp_add,← exp_add,exp_le_exp]
      linarith
    _ ≤ _ := mul_le_mul_of_nonneg_right (le_mul_of_one_le_left (by positivity) ht) (by positivity)

/-- Shift-uniform exponential substitution at the scale of the main term. -/
theorem shifted {m n g k : ℕ} (hg : 0 < g) (hl : g ≤ m)
    (hm : 1000000 * (m:ℝ) ≤ √(n:ℝ)) (hk : |(g:ℝ)*k - n| ≤ (m:ℝ)^2) :
    |(partitions g k:ℝ) - ∑ j ∈ range (g+1),
      (if 24*j<g then bessel g j (partitions g j) ((k:ℝ)-g/24) else 0)| ≤
      Leading.main n * exp (-(1/10000)*√(n:ℝ)) := by
  obtain ⟨hkg,hx,hu,hv⟩ := shifted_range hg hl hm hk
  rw [← replacement_eq]
  exact (partition_bessel hg hkg hx).trans
    (shifted_bound hg (by linarith [show (g:ℝ) ≤ m by exact_mod_cast hl]) hu hv)

end
end A002956.ArcBessel
