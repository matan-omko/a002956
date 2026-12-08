import WideRate
import SumIrregular
import WideUnique

namespace A002956.Wide
open Records Finset

theorem excess_bound {n : ℕ} [NeZero n] (K h C : ℕ → ℕ) :
    excess (@Deep.projectOmitted 0 n _ K) ≤
    ∑ g ∈ n.divisors, (n/g).totient * ∑ b ∈ range (K g),
      Nat.card {a : Local (g*(n/g)) (n/g) b // ¬Regular g (n/g) (h g) (C g) a.val.val} := by
  apply (excess_le_irregular _ (good h C) (regular_injective K h C)).trans_eq
  let D := Σ g : n.divisors, Fin (n/g.val).totient ×
    (Σ b : Deep.dropped 0 K g.val,
      {a : Local n (n/g.val) b.val //
        ¬Regular g.val (n/g.val) (h g.val) (C g.val) a.val.val})
  let equiv : {r : Deep.Omitted 0 K n // ¬good h C r} ≃ D := {
    toFun := fun r => ⟨r.val.1,r.val.2.1,r.val.2.2.1,r.val.2.2.2,r.property⟩
    invFun := fun r => ⟨⟨r.1,r.2.1,r.2.2.1,r.2.2.2.val⟩,r.2.2.2.property⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }
  rw [Nat.card_congr equiv]
  simp only [D,Nat.card_sigma,Nat.card_prod,Nat.card_eq_fintype_card (α := Fin _),Fintype.card_fin]
  rw [← sum_coe_sort n.divisors (fun g => (n/g).totient * ∑ b ∈ range (K g),
      Nat.card {a : Local (g*(n/g)) (n/g) b // ¬Regular g (n/g) (h g) (C g) a.val.val})]
  apply sum_congr rfl
  intro g _
  rw [Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors g.property)]
  have hd : Deep.dropped 0 K g.val = range (K g.val) := by
    ext b
    simp [Deep.dropped]
  rw [hd,← sum_coe_sort (range (K g.val)) (fun b =>
      Nat.card {a : Local n (n/g.val) b // ¬Regular g.val (n/g.val) (h g.val) (C g.val) a.val.val})]

end A002956.Wide

namespace A002956.GeometricSieve
open Filter Asymptotics Real Elementary Descent Records
noncomputable section

theorem slower {σ τ : ℝ} (h : τ ≤ σ) :
    (fun n : ℕ => Z n * exp (-(σ*√n))) =O[atTop]
      (fun n : ℕ => Z n * exp (-(τ*√n))) := by
  refine isBigO_iff.mpr ⟨1,Eventually.of_forall fun n => ?_⟩
  have hz := zpos n
  rw [Real.norm_of_nonneg (by positivity),Real.norm_of_nonneg (by positivity),one_mul]
  exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr
    (neg_le_neg (mul_le_mul_of_nonneg_right h (sqrt_nonneg _)))) hz.le

/-- Localization at every sufficiently small fixed square-root cutoff.
The only use of collision geometry is injectivity on the regular records. -/
theorem exponential_localization :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ →
      ∃ η : ℝ, 0<η ∧ (fun n => actual n - windowCount δ n) =O[atTop]
        (fun n : ℕ => Z n * exp (-(η*√n))) := by
  obtain ⟨e,he⟩ := exists_admissible
  let ε := min (e/16) (1/4)
  have hc := c_pos
  have hep : 0<ε := by have := he.1; unfold ε; positivity
  have hes : ε≤1/4 := min_le_right _ _
  have ha : admissible (16*ε) := by
    have hl : 16*ε≤e := by linarith [show ε≤e/16 from min_le_left _ _]
    exact ⟨by positivity,(mul_le_mul_of_nonneg_left hl (by positivity)).trans he.2⟩
  have ha' : admissible ε :=
    ⟨hep,(mul_le_mul_of_nonneg_left (show ε≤16*ε by linarith) (by positivity)).trans ha.2⟩
  obtain ⟨σ,hs,_,hp⟩ := prepared ha'
  refine ⟨min (ε/2) (σ/16),by positivity,?_⟩
  intro δ hd hδ
  have hde : 2*δ ≤ ε := by linarith [hδ.trans (min_le_left _ _)]
  have hds : 16*δ ≤ σ := by linarith [hδ.trans (min_le_right _ _)]
  obtain ⟨η,hη,hmain⟩ := deduplicated_localization hd
  have hrow := row_rate_aux ha hes hd hde hs hds hp
  have hsum := sum_irregular hd (show 0<σ/4 by positivity) (regularHeight ε) (regularCap ε) hrow
  have hrep : (fun n => (repetitions δ n : ℝ)) =O[atTop]
      (fun n : ℕ => Z n * exp (-(σ/4/2*√n))) := by
    refine IsBigO.trans (isBigO_iff.mpr ⟨1,?_⟩) hsum
    filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    letI : NeZero n := ⟨hn.ne'⟩
    rw [repetitions,dif_neg (NeZero.ne n),Real.norm_of_nonneg (by positivity),
      Real.norm_of_nonneg (by positivity),one_mul]
    exact Nat.cast_le.mpr (Wide.excess_bound (n:=n) _ _ _)
  refine ⟨min η (σ/4/2),by positivity,?_⟩
  have h := (hmain.trans (slower (min_le_left η (σ/4/2)))).sub
    (hrep.trans (slower (min_le_right η (σ/4/2))))
  simpa only [add_sub_right_comm,add_sub_cancel_right,sub_add_cancel] using h

end
end A002956.GeometricSieve
