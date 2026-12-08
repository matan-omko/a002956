import WindowProfile
import ProfileExponential
import SumIrregular

namespace A002956.GeometricSieve
open Filter Real Asymptotics Finset Elementary Descent Correction SieveRates Balance
noncomputable section

/-- Absolute estimates on the outer window control any retained mask
inside it, with the same exponential reserve. -/
private theorem retained_bound {δ σ : ℝ} (hd : 0<δ) (hs : 0<σ) :
    ∀ᶠ n : ℕ in atTop, ∀ m : ℕ, m^2 ≤ n → 2*m<n → 2*(m:ℝ) ≤ δ*√n →
      (∀ g ∈ n.divisors, ∀ b ∈ range (height δ n g),
        |(localCount g b (n/g):ℝ) - (ProfileRow.count g b (n/g):ℝ)/g| ≤
          2*((1+n:ℝ)*Z n*exp (-(σ*√n)))) →
      |(retained m n:ℝ) - Leading.main n * W m n| ≤ 4 * (Z n * exp (-(σ/2*√n))) := by
  filter_upwards [window_bound hd hs] with n hw
  intro m hn hsize hwidth hr
  let d (g b : ℕ) := (localCount g b (n/g):ℝ) - (ProfileRow.count g b (n/g):ℝ)/g
  let F (g b : ℕ) := |d g b|/2
  have hF (g b : ℕ) : 0 ≤ F g b := by unfold F; positivity
  have htot := hw F (fun g hg b hb => by
    unfold F d
    linarith only [hr g hg b hb])
  have hsub (g : ℕ) (hg : g ∈ Correction.rows m n) :
      insert 0 (defects m g) ⊆ range (height δ n g) := by
    intro b hb
    apply (mem_window (row_mem hg).1).mpr
    exact le_trans (by exact_mod_cast retained_radius hg hb : (g:ℝ)*(1+b) ≤ 2*m) hwidth
  rw [window_profile hn hsize,retained]
  push_cast
  rw [← sum_sub_distrib]
  simp_rw [← mul_sub,← sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ g ∈ Correction.rows m n, 2 * (((n/g).totient:ℝ) *
        ∑ b ∈ range (height δ n g), F g b) := by
      refine sum_le_sum fun g hg => ?_
      rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg _),mul_left_comm]
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
      apply (abs_sum_le_sum_abs _ _).trans
      have hh := mul_le_mul_of_nonneg_left
        (sum_le_sum_of_subset_of_nonneg (f:=F g) (hsub g hg) (fun i _ _ => hF _ _))
          (show (0:ℝ)≤2 by norm_num)
      refine le_trans ?_ hh
      rw [mul_sum]
      exact sum_le_sum (fun b _ => by unfold F d; linarith)
    _ ≤ ∑ g ∈ n.divisors, 2 * (((n/g).totient:ℝ) *
        ∑ b ∈ range (height δ n g), F g b) :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun g _ _ =>
        mul_nonneg (by norm_num) (mul_nonneg (Nat.cast_nonneg _) (sum_nonneg (fun i _ => hF g i))))
    _ ≤ _ := by rw [←mul_sum]; linarith only [htot]

def CongruenceEstimate : Prop :=
  ∃ δ σ : ℝ, 0<δ ∧ 0<σ ∧ ∀ᶠ n : ℕ in atTop, ∀ g q b : ℕ, 0<g → n=g*q →
    (g:ℝ)*(1+b) ≤ δ*√n →
    |(localCount g b q:ℝ) - (freeCount g b q:ℝ)/g| ≤
      (1+n:ℝ)*Z n*exp (-(σ*√n))

theorem retained_transfer (hc : CongruenceEstimate) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ → ∃ η : ℝ, 0<η ∧
      (fun n : ℕ => (retained ⌊δ * √(n:ℝ)⌋₊ n :ℝ) - Leading.main n * W ⌊δ * √(n:ℝ)⌋₊ n)
        =O[atTop] (fun n : ℕ => Z n * exp (-(η*√n))) := by
  obtain ⟨δ₁,σ₁,hd₁,hs₁,h₁⟩ := hc
  obtain ⟨δ₂,σ₂,hd₂,hs₂,h₂⟩ := profile_exponential
  let D := min δ₁ δ₂
  let σ := min σ₁ σ₂
  have hd : 0<D := lt_min hd₁ hd₂
  have hs : 0<σ := lt_min hs₁ hs₂
  refine ⟨min 1 (D/2),by positivity,?_⟩
  intro δ hδ hδ'
  have hδ₁ := (le_min_iff.mp hδ').1
  have hδ₂ := (le_min_iff.mp hδ').2
  refine ⟨σ/2,by positivity,isBigO_iff.mpr ⟨4,?_⟩⟩
  filter_upwards [h₁,h₂,retained_bound hd hs,
    power_gap (by norm_num : (1/2:ℝ)<1) (3*δ),eventually_gt_atTop (0:ℕ)]
    with n hc hp hw hbig hn
  have hz := zpos n
  rw [Real.norm_eq_abs,Real.norm_of_nonneg (by positivity)]
  let m := ⌊δ * √(n:ℝ)⌋₊
  have hm : (m:ℝ) ≤ δ*√n := Nat.floor_le (by positivity)
  have hm₁ : m^2 ≤ n := by
    have h : (m:ℝ) ≤ √(n:ℝ) := hm.trans (mul_le_of_le_one_left (by positivity) hδ₁)
    exact_mod_cast (pow_le_pow_left₀ (by positivity) h 2).trans_eq (Real.sq_sqrt (by positivity))
  have hm₂ : 2*m<n := by
    rw [← sqrt_eq_rpow,rpow_one] at hbig
    exact_mod_cast (show 2*(m:ℝ)<n by linarith [show 0<δ*√(n:ℝ) by positivity])
  have hm₃ : 2*(m:ℝ) ≤ D*√n := by
    linarith [mul_le_mul_of_nonneg_right hδ₂ (Real.sqrt_nonneg (n:ℝ))]
  refine hw m hm₁ hm₂ hm₃ ?_
  intro g hg b hb
  have gp := Nat.pos_of_mem_divisors hg
  have gd := (Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hg)).symm
  have hmem := (mem_window gp).mp hb
  have emin {s : ℝ} (h : σ ≤ s) :
      (1+n:ℝ)*Z n*exp (-(s*√n)) ≤ (1+n:ℝ)*Z n*exp (-(σ*√n)) := by
    gcongr
  have hA := (hc g (n/g) b gp gd (hmem.trans (mul_le_mul_of_nonneg_right
    (min_le_left _ _) (sqrt_nonneg _)))).trans (emin (min_le_left _ _))
  have hB := (hp g (n/g) b gp gd (hmem.trans (mul_le_mul_of_nonneg_right
    (min_le_right _ _) (sqrt_nonneg _)))).trans (emin (min_le_right _ _))
  refine (abs_sub_le _ ((freeCount g b (n/g):ℝ)/g) _).trans ?_
  rw [← sub_div,abs_div,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) g)]
  linarith only [hA,hB,div_le_self
    (abs_nonneg ((freeCount g b (n/g):ℝ)-ProfileRow.count g b (n/g)))
    (show (1:ℝ)≤g by exact_mod_cast gp)]

end
end A002956.GeometricSieve
