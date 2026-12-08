import SievePool
import LowFrame

/-! Uniform Fourier bound for the eligible pool. The high labels form a
free product before coefficient extraction. The low projection is
bounded by the number of profiles times the residual Euler factors. -/
namespace A002956.ColorSieve
open Real Finset Balance LiftedParts
noncomputable section
variable {g q b : ℕ}

lemma high_factor (l : Counts (g*q)) (ζ z : ℂ) :
    ∑ w : Slots g q b, ζ^weight (l+extra w) * z^pm q (l+extra w) =
      ζ^weight l * z^pm q l *
        ∏ i : HighIx g q b, ∑ k : Fin (q+b+1), (ζ^i.val.val * z^(size q i.val))^k.val := by
  rw [Fintype.prod_sum (fun i : HighIx g q b => fun k : Fin (q+b+1) =>
    (ζ^i.val.val*z^(size q i.val))^k.val),mul_sum]
  apply sum_congr rfl
  intro w _
  rw [weight_add,pm_add,weight_extra,pm_extra,pow_add,pow_add]
  simp only [mul_pow,← pow_mul,Finset.prod_mul_distrib,Finset.prod_pow_eq_pow_sum]
  ring

lemma frame_bound (l : Counts (g*q)) (hg : 0<g) (hq : 0<q)
    {r : ℝ} (hr : 0<r) (hu : r<1) {ζ : ℂ} (hp : ζ^(g*q)=1) (hn : ζ^q ≠ 1) (hζ : ‖ζ‖=1) :
    ‖∑ w : Slots g q b, if pm q (l+extra w)=q+b then ζ^weight (l+extra w) else 0‖ * r^(q+b) ≤
      r^pm q l * ((∏ i : HighIx g q b, (1-r^(size q i.val))⁻¹) * exp (-benefit g q b r)) := by
  apply circle_coef univ (q+b) (fun w => pm q (l+extra w)) (fun w => ζ^weight (l+extra w)) hr
  intro z hz
  rw [high_factor,norm_mul,norm_mul,norm_pow,norm_pow,hζ,one_pow,one_mul,hz]
  exact mul_le_mul_of_nonneg_left (high_product hg hq hp hn hζ hr hu hz) (by positivity)

theorem character_bound {g q b : ℕ} [Fintype (Balance.Pool g b q)] (hg : 0<g) (room : 2*b<q)
    {r : ℝ} (hr : 0<r) (hu : r<1) {ζ : ℂ} (hp : ζ^(g*q)=1) (hn : ζ^q ≠ 1) (hζ : ‖ζ‖=1) :
    ‖∑ v : Balance.Pool g b q, ζ^(weight v.val)‖ * r^(q+b) ≤
      (Nat.card (LiftedParts.Profile g b):ℝ) * (∏ i : Fin (g*q), (1-r^(LiftedParts.size q i))⁻¹) *
       Real.exp (-benefit g q b r) := by
  classical
  have hq : 0 < q := by omega
  have hnon : 0 ≤ (∏ i : HighIx g q b, (1-r^(size q i.val))⁻¹) * exp (-benefit g q b r) :=
    mul_nonneg (prod_nonneg fun i _ => inv_nonneg.mpr (sub_nonneg.mpr
      (pow_le_one₀ hr.le hu.le))) (exp_pos _).le
  rw [pool_sum (g:=g) (q:=q) (b:=b) (fun v => ζ^weight v)]
  apply (mul_le_mul_of_nonneg_right (norm_sum_le _ _) (by positivity : 0 ≤ r^(q+b))).trans
  rw [sum_mul]
  apply (sum_le_sum fun l _ => frame_bound (b:=b) l hg hq hr hu hp hn hζ).trans
  rw [← sum_mul]
  apply (mul_le_mul_of_nonneg_right (low_sum hg room hr hu) hnon).trans
  rw [← Fintype.prod_subtype_mul_prod_subtype (High q b) (fun i : Fin (g*q) => (1-r^size q i)⁻¹)]
  apply le_of_eq
  ac_rfl

end
end A002956.ColorSieve
