import Mathlib

/-! # Moment comparison beyond all fixed powers

Passing from a signed expansion to a nonnegative moment sequence costs at
most a Gevrey-half error. The argument is independent of the enumeration.
-/
noncomputable section
namespace A002956.Joint
open Filter Real
open scoped Topology

theorem positive_of_type {M w : ℕ → ℝ} {a : ℝ} (ha : 0 < a)
    (hp : ∀ᶠ m in atTop, 0 ≤ M m)
    (ht : Tendsto (fun m => w m * M m ^ ((m:ℝ)⁻¹)) atTop (𝓝 a)) :
    ∀ᶠ m in atTop, 0 < M m := by
  filter_upwards [hp, ht.eventually_const_lt ha, eventually_gt_atTop 0] with m hm hv h0
  refine hm.lt_of_ne fun h => ?_
  rw [← h, Real.zero_rpow (by positivity : (m:ℝ)⁻¹ ≠ 0), mul_zero] at hv
  exact lt_irrefl _ hv

theorem dominated_power {M w u : ℕ → ℝ} {a b : ℝ} (ha : 0 < a)
    (hw : ∀ᶠ m in atTop, 0 < w m) (hp : ∀ᶠ m in atTop, 0 ≤ M m)
    (ht : Tendsto (fun m => w m * M m ^ ((m:ℝ)⁻¹)) atTop (𝓝 a))
    (hu : ∀ᶠ m in atTop, 0 ≤ u m) (hb : b < a) (hc : ∀ᶠ m in atTop, w m * u m ≤ b) :
    Tendsto (fun m => u m ^ m / M m) atTop (𝓝 0) := by
  obtain ⟨d,hd,hda⟩ := exists_between (max_lt hb ha)
  have hd0 : 0 < d := (max_lt_iff.mp hd).2
  let q := max b 0 / d
  have hq : 0 ≤ q := div_nonneg (le_max_right _ _) hd0.le
  have hq' : q < 1 := (div_lt_one hd0).mpr hd
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_pow_atTop_nhds_zero_of_lt_one hq hq') ?_ ?_
  · filter_upwards [hu,hp] with m humm hpm
    exact div_nonneg (pow_nonneg humm _) hpm
  filter_upwards [hw,positive_of_type ha hp ht,hu,hc,ht.eventually_const_lt hda,
    eventually_gt_atTop 0] with m hw' hm0 hu' hc' hmt hm
  have h : u m ≤ q * M m ^ ((m:ℝ)⁻¹) := by
    apply le_of_mul_le_mul_left _ hw'
    calc
      _ ≤ max b 0 := hc'.trans (le_max_left _ _)
      _ = q * d := (div_mul_cancel₀ _ hd0.ne').symm
      _ ≤ q * (w m * M m ^ ((m:ℝ)⁻¹)) := mul_le_mul_of_nonneg_left hmt.le hq
      _ = _ := by ring
  have hh := pow_le_pow_left₀ hu' h m
  rw [mul_pow, Real.rpow_inv_natCast_pow hm0.le hm.ne'] at hh
  exact (div_le_iff₀ hm0).mpr hh

theorem equivalent_type {α : Type*} {l : Filter α} {s : α → ℕ} {w M E : α → ℝ}
    {a t : ℝ} (hs : Tendsto s l atTop)
    (hp : ∀ᶠ i in l, 0 < M i)
    (ha : Tendsto (fun i => w i * M i ^ ((s i:ℝ)⁻¹)) l (𝓝 a))
    (ht : 0 < t) (he : Tendsto (fun i => E i / M i) l (𝓝 t)) :
    Tendsto (fun i => w i * E i ^ ((s i:ℝ)⁻¹)) l (𝓝 a) := by
  have hz : Tendsto (fun i => (s i:ℝ)⁻¹) l (𝓝 0) :=
    (tendsto_natCast_atTop_atTop.comp hs).inv_tendsto_atTop
  have hg := ha.mul (he.rpow hz (Or.inl ht.ne'))
  rw [Real.rpow_zero, mul_one] at hg
  refine hg.congr' ?_
  filter_upwards [hp, he.eventually_const_lt ht] with i hi he'
  rw [mul_assoc, ← Real.mul_rpow hi.le he'.le, mul_div_cancel₀ _ hi.ne']

/-- A signed uniform expansion gives a positive moment approximation even
when positivity of the correcting function is only eventual. -/
theorem clipped_expansion {Y S : ℕ → ℝ} {Z c : ℕ → ℕ → ℝ} {A B K : ℝ}
    (hy : ∀ n, 0 ≤ Y n) (ha : 0 ≤ A) (hb : 0 ≤ B) (hk : 1 ≤ K)
    (hS : ∀ n, |S n| ≤ K) (hs : ∀ᶠ n in atTop, 0 ≤ S n)
    (hc : ∀ m : ℕ, 0 < m → ∀ n, |c m n| ≤ (B * √(m:ℝ))^m)
    (hz : ∀ m : ℕ, 0 < m → ∀ n, |Z m n - Y n ^ m * S n| ≤ (A * √(m:ℝ))^m) :
    ∃ (T : ℕ → ℝ) (C : ℝ), 0 < C ∧ (∀ n, 0 ≤ T n) ∧ (∀ n, T n ≤ C) ∧
      ∀ m : ℕ, 0 < m → ∀ n, |c m n| ≤ (C * √(m:ℝ))^m ∧
        |Z m n - Y n ^ m * T n| ≤ (C * √(m:ℝ))^m := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp hs
  let T := fun n => max (S n) 0
  let L := ∑ n ∈ Finset.range N, Y n
  have hl : 0 ≤ L := Finset.sum_nonneg fun n _ => hy n
  have hk' : 0 < K := lt_of_lt_of_le zero_lt_one hk
  let D := A+B+K+K*L
  have hd : 0 < D := by unfold D; positivity
  have ha' : A ≤ D := by unfold D; linarith [mul_nonneg hk'.le hl]
  have hb' : B ≤ D := by unfold D; linarith [mul_nonneg hk'.le hl]
  have hk'' : K ≤ D := by unfold D; linarith [mul_nonneg hk'.le hl]
  have hkl : K*L ≤ D := by unfold D; linarith
  have hD : D ≤ 2*D := by linarith
  refine ⟨T,2*D,by positivity,fun n => le_max_right _ _,fun n =>
    (max_le ((le_abs_self _).trans (hS n)) hk'.le).trans (hk''.trans hD),?_⟩
  intro m hm n
  refine ⟨(hc m hm n).trans (pow_le_pow_left₀ (by positivity)
    (mul_le_mul_of_nonneg_right (hb'.trans hD) (sqrt_nonneg _)) _),?_⟩
  have hsmall : |Y n ^ m * S n - Y n ^ m * T n| ≤ (D * √(m:ℝ))^m := by
    by_cases hs' : 0 ≤ S n
    · rw [show T n = S n from max_eq_left hs',sub_self,abs_zero]
      positivity
    have hn : Y n ≤ L := Finset.single_le_sum (f := Y) (fun i _ => hy i)
      (Finset.mem_range.mpr (lt_of_not_ge (fun h => hs' (hN n h))))
    rw [show T n = 0 from max_eq_right (not_le.mp hs').le,mul_zero,sub_zero,abs_mul,
        abs_of_nonneg (pow_nonneg (hy n) m), mul_comm]
    have h1 : 1 ≤ √(m:ℝ) := Real.one_le_sqrt.mpr (by exact_mod_cast hm)
    calc
      _ ≤ K^m * L^m := mul_le_mul ((hS n).trans (le_self_pow₀ hk hm.ne'))
        (pow_le_pow_left₀ (hy n) hn _) (pow_nonneg (hy _) _) (by positivity)
      _ ≤ _ := by
        rw [← mul_pow]
        exact pow_le_pow_left₀ (by positivity) (hkl.trans (le_mul_of_one_le_right hd.le h1)) _
  calc
    _ ≤ |Z m n - Y n ^ m * S n| + |Y n ^ m * S n - Y n ^ m * T n| := abs_sub_le _ _ _
    _ ≤ (D * √(m:ℝ))^m + (D * √(m:ℝ))^m := add_le_add
      ((hz m hm n).trans (pow_le_pow_left₀ (by positivity)
        (mul_le_mul_of_nonneg_right ha' (sqrt_nonneg _)) _)) hsmall
    _ ≤ _ := by
      rw [← two_mul,mul_assoc (2:ℝ) D,mul_pow (2:ℝ)]
      exact mul_le_mul_of_nonneg_right (le_self_pow₀ (by norm_num : (1:ℝ) ≤ 2) hm.ne') (by positivity)

end A002956.Joint

namespace A002956.Joint
open Filter Real
open scoped Topology

/-- Stability of a supremum under a uniform perturbation of the summand. -/
theorem sup_compare {u v : ℕ → ℝ} {e : ℝ} (h : BddAbove (Set.range u))
    (hd : ∀ n, |u n - v n| ≤ e) :
    BddAbove (Set.range v) ∧ |sSup (Set.range v) - sSup (Set.range u)| ≤ e := by
  have hv : ∀ n, v n ≤ sSup (Set.range u) + e := by
    intro n
    linarith only [le_csSup h (Set.mem_range_self n), (abs_le.mp (hd n)).1]
  have h' : BddAbove (Set.range v) := ⟨_, by rintro _ ⟨n,rfl⟩; exact hv n⟩
  refine ⟨h', abs_le.mpr ⟨?_,?_⟩⟩
  · have hr : sSup (Set.range u) ≤ sSup (Set.range v) + e := by
      apply csSup_le (Set.range_nonempty _)
      rintro _ ⟨n,rfl⟩
      linarith only [le_csSup h' (Set.mem_range_self n), (abs_le.mp (hd n)).2]
    linarith only [hr]
  · have hr : sSup (Set.range v) ≤ sSup (Set.range u) + e := by
      apply csSup_le (Set.range_nonempty _)
      rintro _ ⟨n,rfl⟩
      exact hv n
    linarith only [hr]

/-- Supremal bounds carry over with their full asymptotic equivalence,
not just exponential type, when the perturbation is relatively negligible. -/
theorem sup_equivalent {u v : ℕ → ℕ → ℝ} {e : ℕ → ℝ}
    (h : ∀ᶠ m in atTop, BddAbove (Set.range (u m)))
    (hp : ∀ᶠ m in atTop, 0 < sSup (Set.range (u m)))
    (hd : ∀ᶠ m in atTop, ∀ n, |u m n - v m n| ≤ e m)
    (he : Tendsto (fun m => e m / sSup (Set.range (u m))) atTop (𝓝 0)) :
    (∀ᶠ m in atTop, BddAbove (Set.range (v m))) ∧
    Tendsto (fun m => sSup (Set.range (v m)) / sSup (Set.range (u m))) atTop (𝓝 1) := by
  refine ⟨(h.and hd).mono fun _ h' => (sup_compare h'.1 h'.2).1, ?_⟩
  have hlo := (tendsto_const_nhds (x := (1:ℝ))).sub he
  have hhi := (tendsto_const_nhds (x := (1:ℝ))).add he
  rw [sub_zero] at hlo
  rw [add_zero] at hhi
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi ?_ ?_
  · filter_upwards [h,hp,hd] with m hm hpos hdm
    have hle := (abs_le.mp (sup_compare hm hdm).2).1
    rw [← div_self hpos.ne', ← sub_div,div_le_div_iff_of_pos_right hpos]
    linarith only [hle]
  · filter_upwards [h,hp,hd] with m hm hpos hdm
    have hle := (abs_le.mp (sup_compare hm hdm).2).2
    rw [← div_self hpos.ne', ← add_div,div_le_div_iff_of_pos_right hpos]
    linarith only [hle]

end A002956.Joint
