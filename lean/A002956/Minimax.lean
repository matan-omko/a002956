import A002956.PowerMain
import A002956.LeadingResult
import A002956.WeightNorm

/-! # Worst-case relative error at a fixed order
The eventual upper bound convention also covers unbounded competitors,
for which the set of finite upper bounds is empty. -/

namespace A002956.Power
open Finset Filter Topology Asymptotics
noncomputable section

def AtMost (K : ℕ) (U : ℕ → ℝ) (c : ℝ) : Prop :=
  ∀ r > c, ∀ᶠ n in atTop, relError U n / x n ^ (K+1) ≤ r

def scaled (K : ℕ) (U : ℕ → ℝ) (n : ℕ) : ℝ :=
  (normalized n - U n / Leading.main n) / x n ^ (K+1)

variable {K : ℕ} {U R : ℕ → ℝ} {c : ℝ}

theorem positive_main {n : ℕ} (hn : 0<n) : 0 < Leading.main n := by
  have ht : 0 < (n.totient:ℝ) := by exact_mod_cast Nat.totient_pos.mpr hn
  unfold Leading.main
  positivity

theorem normalized_limit : Tendsto normalized atTop (𝓝 1) :=
  leading_of_truncation Circle.truncation

theorem scaled_abs (K : ℕ) (U : ℕ → ℝ) {n : ℕ} (hn : 0<n) :
    |scaled K U n| = relError U n / x n ^ (K+1) * normalized n := by
  have ha : 0 < actual n := Nat.cast_pos.mpr (a_pos hn)
  have hp : 0 < x n := by unfold x; positivity
  have hm := positive_main hn
  rw [scaled,normalized,← sub_div,abs_div,abs_div,abs_of_pos hm,
    abs_of_pos (pow_pos hp _),relError]
  field_simp
  ring

theorem AtMost.bigO (h : AtMost K U c) :
    (fun n => normalized n - U n / Leading.main n) =O[atTop]
      (fun n => x n ^ (K+1)) := by
  let r := max c 0 + 1
  have hr : c < r := lt_of_le_of_lt (le_max_left _ _) (lt_add_one _)
  have hr' : 0 < r := lt_of_le_of_lt (le_max_right _ _) (lt_add_one _)
  refine isBigO_iff.mpr ⟨r*2,?_⟩
  filter_upwards [h r hr, normalized_limit.eventually (lt_mem_nhds zero_lt_one),
    normalized_limit.eventually (gt_mem_nhds (by norm_num : (1:ℝ)<2)),
    eventually_gt_atTop (0:ℕ)] with n h₁ h₂ h₃ hn
  have hx : 0 < x n ^ (K+1) := by unfold x; positivity
  have hu := (scaled_abs K U hn).trans_le
    (mul_le_mul h₁ (le_of_lt h₃) (le_of_lt h₂) hr'.le)
  rw [scaled,abs_div,abs_of_pos hx] at hu
  rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos hx]
  exact (div_le_iff₀ hx).mp hu

theorem AtMost.profile (h : AtMost K U c)
    (he : Tendsto (fun n => scaled K U n - R n) atTop (𝓝 0))
    {p : ℕ} (hp : 0 < p) (hper : Function.Periodic R p) (d : ℕ) :
    |R d| ≤ c := by
  apply le_of_forall_gt_imp_ge_of_dense
  intro r hr
  have ht : Tendsto (fun j : ℕ => d + j*p) atTop atTop :=
    tendsto_atTop.2 fun b => by
      filter_upwards [eventually_ge_atTop b] with j hj
      exact (hj.trans (Nat.le_mul_of_pos_right j hp)).trans (Nat.le_add_left _ _)
  have hl : Tendsto (fun j : ℕ => scaled K U (d + j*p)) atTop (𝓝 (R d)) := by
    have hs := (he.comp ht).add_const (R d)
    rw [zero_add] at hs
    exact hs.congr fun j => by
      have hj : R (d+j*p) = R d := hper.nat_mul j d
      simp only [Function.comp_apply,hj,sub_add_cancel]
  have hu := (normalized_limit.comp ht).const_mul r
  rw [mul_one] at hu
  apply le_of_tendsto_of_tendsto hl.abs hu
  refine ht.eventually (p := fun n => |scaled K U n| ≤ r * normalized n) ?_
  filter_upwards [h r hr, eventually_gt_atTop (0:ℕ),
    normalized_limit.eventually (lt_mem_nhds zero_lt_one)] with n h₁ hn h₂
  rw [scaled_abs K U hn]
  exact mul_le_mul_of_nonneg_right h₁ (le_of_lt h₂)

theorem atMost_of_profile
    (he : Tendsto (fun n => scaled K U n - R n) atTop (𝓝 0))
    (h : ∀ n : ℕ, 0<n → |R n| ≤ c) : AtMost K U c := by
  intro r hr
  have ht := (he.abs.add_const c).div normalized_limit one_ne_zero
  rw [abs_zero, zero_add, div_one] at ht
  filter_upwards [ht.eventually (gt_mem_nhds hr), eventually_gt_atTop (0:ℕ),
    normalized_limit.eventually (lt_mem_nhds zero_lt_one)] with n he' hn hp
  have hu : |scaled K U n| ≤ |scaled K U n - R n| + c :=
    calc
      _ = |scaled K U n - R n + R n| := by rw [sub_add_cancel]
      _ ≤ _ := (abs_add_le _ _).trans (add_le_add le_rfl (h n hn))
  rw [scaled_abs K U hn] at hu
  exact ((le_div_iff₀ (show 0<normalized n from hp)).2 hu).trans (le_of_lt he')

end
end A002956.Power

/-! Approximation through the first omitted order by arbitrary linear
combinations of the retained divisor weights. -/

namespace A002956.Power
open Finset Filter Asymptotics Topology
noncomputable section

/-- Each coefficient, including the first omitted one, may use any of the
first K+1 rows with independent real coefficients. -/
def UsesRows (K : ℕ) (U : ℕ → ℝ) : Prop :=
  ∃ v : ℕ → ℕ → ℝ,
    (fun n => U n / Leading.main n -
      trunc (fun k n => ∑ g ∈ Icc 1 (K+1), v k g * w g n) (K+1) n)
        =o[atTop] (fun n => x n ^ (K+1))

theorem row_periodic (m : ℕ) (u : ℕ → ℝ) :
    ∃ p : ℕ, 0 < p ∧ Function.Periodic (fun n => ∑ g ∈ Icc 1 m, u g * w g n) p := by
  refine ⟨∏ g ∈ Icc 1 m, g * rad g,
    prod_pos (fun g hg => Nat.mul_pos (mem_Icc.mp hg).1 (rad_pos g)), ?_⟩
  apply (periodic_sum_iff _ u (fun g hg => (mem_Icc.mp hg).1)).mpr
  exact fun g hg _ => dvd_prod_of_mem (fun g => g * rad g) hg

theorem row_pad (a : ℕ → ℕ → ℝ) {k m : ℕ} (hk : k+1 ≤ m) (n : ℕ) :
    C a k n = ∑ g ∈ Icc 1 m, (if g ≤ k+1 then weight a k g else 0) * w g n := by
  rw [C]
  calc
    _ = ∑ g ∈ Icc 1 (k+1), (if g ≤ k+1 then weight a k g else 0) * w g n := by
      exact sum_congr rfl fun g hg => by rw [if_pos (mem_Icc.mp hg).2]
    _ = _ := by
      refine sum_subset (Icc_subset_Icc le_rfl hk) ?_
      intro g hg hn
      rw [if_neg (fun h => hn (mem_Icc.mpr ⟨(mem_Icc.mp hg).1,h⟩)),zero_mul]

theorem series_usesRows (K : ℕ) (P : ℕ → ℕ → ℝ)
    (hp : P=partitionPart ∨ P=Deep.elementary (K+1)) :
    UsesRows K (Deep.series (K+1) P) := by
  obtain ⟨b,hb,ht⟩ := probe K P hp
  refine ⟨fun k g => if g ≤ k+1 then weight b k g else 0,
    (ht.trans_isLittleO (next_power_small (K+1))).congr (fun n => ?_) (fun _ => rfl)⟩
  congr 1
  apply sum_congr rfl
  intro k hk
  have h := mem_range.mp hk
  by_cases hlt : k ≤ K
  · rw [row_pad b (Nat.succ_le_succ hlt)]
  · have he : k = K+1 := by omega
    subst k
    rw [C,← Nat.Icc_insert_succ_right (show 1 ≤ K+1+1 by omega),
      sum_insert (by simp)]
    have hz : weight b (K+1) (K+2) = 0 := by simp [weight,amplitude,hb]
    rw [hz,zero_mul,zero_add]
    congr 1
    apply sum_congr rfl
    intro g hg
    simp only [if_pos (show g ≤ K+1+1 from (mem_Icc.mp hg).2.trans (Nat.le_succ _))]

end
end A002956.Power

/-! # Approximation with prescribed periodic coefficients

The class of allowed coefficient functions need not be linear or closed.
Feasibility at a given error bound is exactly a finite-profile fitting problem.
-/
namespace A002956.Power
open Finset Filter Topology Asymptotics
noncomputable section

def Uses (V : (ℕ → ℝ) → Prop) (K : ℕ) (U : ℕ → ℝ) : Prop :=
  ∃ b : ℕ → ℕ → ℝ, (∀ k, V (b k)) ∧
    (fun n => U n / Leading.main n - trunc b (K+1) n) =o[atTop] (fun n => x n^(K+1))

variable {a : ℕ → ℕ → ℝ} {K : ℕ} {U f : ℕ → ℝ} {c : ℝ} {V : (ℕ → ℝ) → Prop}

private theorem profile_limit (ha : Local a) {b : ℕ → ℕ → ℝ}
    (he : (fun n => U n / Leading.main n - trunc b (K+1) n) =o[atTop]
      (fun n => x n^(K+1))) (hlow : ∀ k ≤ K, C a k = b k) :
    Tendsto (fun n => scaled K U n - (C a (K+1) n - b (K+1) n)) atTop (𝓝 0) := by
  apply ((ha.good.little (K+1)).sub he).tendsto_div_nhds_zero.congr'
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  have hx : 0 < x n := by unfold x; positivity
  have hs : trunc (C a) K n = trunc b K n :=
    sum_congr rfl fun k hk => by rw [hlow k (Nat.le_of_lt_succ (mem_range.mp hk))]
  have add (u : ℕ → ℕ → ℝ) : trunc u (K+1) n = trunc u K n + u (K+1) n * x n^(K+1) :=
    sum_range_succ _ _
  rw [scaled,add,add,hs]
  field_simp
  ring

/-- The attainable error bounds are exactly those for which all lower coefficients
are available and the next coefficient can be approximated to this accuracy. -/
theorem Local.approximation_iff (ha : Local a)
    (hp : ∀ f, V f → ∃ p : ℕ, 0<p ∧ Function.Periodic f p) :
    (∃ U, Uses V K U ∧ AtMost K U c) ↔
      (∀ k ≤ K, V (C a k)) ∧ ∃ f, V f ∧ ∀ n, |C a (K+1) n - f n| ≤ c := by
  constructor
  · rintro ⟨U,⟨b,hb,he⟩,hc⟩
    have hper := fun k => hp (b k) (hb k)
    have h₁ := lower_little (Nat.le_succ K) hper he
    have ht := ((hc.bigO.trans_isLittleO (next_power_small K)).add h₁).congr
      (fun n => sub_add_sub_cancel _ _ _) (fun _ => rfl)
    have hlo (k : ℕ) (hk : k ≤ K) := ha.good.unique_le K ht (periodic_family a) hper hk
    refine ⟨fun k hk => hlo k hk ▸ hb k, b (K+1), hb _, ?_⟩
    obtain ⟨p,hp,hp'⟩ := periodic_family a (K+1)
    obtain ⟨q,hq,hq'⟩ := hper (K+1)
    have hcp : Function.Periodic (C a (K+1)) (q*p) := by simpa using hp'.nat_mul q
    have hbp : Function.Periodic (b (K+1)) (q*p) := by simpa [mul_comm] using hq'.nat_mul p
    exact hc.profile (profile_limit ha he hlo) (Nat.mul_pos hq hp) (hcp.sub hbp)
  · rintro ⟨hl,f,hf,hb⟩
    let b := fun k => if k ≤ K then C a k else f
    let U := fun n => Leading.main n * trunc b (K+1) n
    have he : (fun n => U n / Leading.main n - trunc b (K+1) n) =o[atTop]
        (fun n => x n^(K+1)) := by
      refine (isLittleO_zero _ _).congr' ?_ EventuallyEq.rfl
      filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
      simp only [U, mul_div_cancel_left₀ _ (positive_main hn).ne', sub_self]
    refine ⟨U,⟨b,fun k => ?_,he⟩,atMost_of_profile (profile_limit ha he
      (fun k hk => (if_pos hk).symm)) ?_⟩
    · dsimp only [b]; split
      · exact hl k ‹_›
      · exact hf
    · intro n _
      simpa only [b,if_neg (Nat.not_succ_le_self K)] using hb n

/-- The original linear class is a specialization. -/
def LinearRows (L : ℕ) (f : ℕ → ℝ) :=
  ∃ u : ℕ → ℝ, f = fun n => ∑ g ∈ Icc 1 L, u g * w g n

theorem uses_linear : Uses (LinearRows (K+1)) K U ↔ UsesRows K U := by
  constructor
  · rintro ⟨b,hb,he⟩
    unfold LinearRows at hb
    choose u hu using hb
    have h : b = fun k n => ∑ g ∈ Icc 1 (K+1), u k g * w g n := funext hu
    exact ⟨u,h ▸ he⟩
  · rintro ⟨u,h⟩
    exact ⟨_,fun k => ⟨u k,rfl⟩,h⟩

end
end A002956.Power

/-! # Optimal relative error using a fixed set of divisor rows -/

namespace A002956.Power
open Finset Filter Topology Asymptotics
noncomputable section

/-- The diagonal coefficient divided by the exact norm of its extraction functional. -/
def bestConstant (K : ℕ) : ℝ :=
  let m := K+2
  factor m * ((Deep.coeff m 0 : ℝ) * Leading.amplitude m) /
    ((2:ℝ)^m.primeFactors.card * (m.totient:ℝ))

variable {a : ℕ → ℕ → ℝ} {K : ℕ} {U : ℕ → ℝ} {c : ℝ}

theorem Local.best_eq (ha : Local a) (K : ℕ) :
    bestConstant K = weight a (K+1) (K+2) /
      ((2:ℝ)^(K+2).primeFactors.card * ((K+2).totient:ℝ)) := by
  rw [ha.diagonal]
  rfl

theorem bestConstant_pos (K : ℕ) : 0 < bestConstant K := by
  obtain ⟨a,ha⟩ := exists_local
  rw [ha.best_eq]
  have ht := Nat.totient_pos.mpr (Nat.succ_pos (K+1))
  exact div_pos (ha.diagonal_pos _) (by positivity)

private theorem linear_iff (ha : Local a) :
    (∃ U, UsesRows K U ∧ AtMost K U c) ↔
    ∃ v : ℕ → ℝ, v (K+2) = weight a (K+1) (K+2) ∧
      ∀ n, |∑ g ∈ Icc 1 (K+2), v g * w g n| ≤ c := by
  have hp : ∀ f, LinearRows (K+1) f → ∃ p : ℕ, 0<p ∧ Function.Periodic f p := by
    rintro _ ⟨u,rfl⟩
    exact row_periodic _ u
  have hl : ∀ k ≤ K, LinearRows (K+1) (C a k) :=
    fun k hk => ⟨_,funext (row_pad a (Nat.succ_le_succ hk))⟩
  simp_rw [← uses_linear]
  rw [ha.approximation_iff hp, and_iff_right hl]
  constructor
  · rintro ⟨_,⟨u,rfl⟩,hu⟩
    let v := fun g => weight a (K+1) g - if g = K+2 then 0 else u g
    refine ⟨v,by simp [v],fun n => ?_⟩
    refine le_trans (le_of_eq (congrArg (fun r : ℝ => |r|) ?_)) (hu n)
    simp only [v,sub_mul,sum_sub_distrib,C]
    congr 1
    rw [← Nat.Icc_insert_succ_right (show 1 ≤ K+1+1 by omega),sum_insert (by simp),
      if_pos rfl,zero_mul,zero_add]
    apply sum_congr rfl
    intro g hg
    rw [if_neg (Nat.ne_of_lt (Nat.lt_succ_of_le (mem_Icc.mp hg).2))]
  · rintro ⟨v,hv,h⟩
    refine ⟨_,⟨fun g => weight a (K+1) g - v g,rfl⟩,fun n => ?_⟩
    refine le_trans (le_of_eq (congrArg (fun r : ℝ => |r|) ?_)) (h n)
    simp only [C,sub_mul,sum_sub_distrib]
    rw [← Nat.Icc_insert_succ_right (show 1 ≤ K+1+1 by omega),
      sum_insert (by simp),sum_insert (by simp),hv]
    ring

theorem UsesRows.lower (hu : UsesRows K U) (hc : AtMost K U c) : bestConstant K ≤ c := by
  obtain ⟨a,ha⟩ := exists_local
  obtain ⟨v,hv,he⟩ := (linear_iff ha).mp ⟨U,hu,hc⟩
  obtain ⟨d,_,hd⟩ := dual_bound (Nat.succ_pos (K+1)) v
  rw [hv,abs_of_pos (ha.diagonal_pos _)] at hd
  rw [ha.best_eq]
  exact hd.trans (he d)

/-- The minimum is attained. The definition via eventual upper bounds
avoids assigning a finite limsup to a competitor with unbounded error. -/
theorem minimax (K : ℕ) :
    IsLeast {c : ℝ | ∃ U, UsesRows K U ∧ AtMost K U c} (bestConstant K) := by
  refine ⟨?_,fun _ ⟨_,hu,hc⟩ => hu.lower hc⟩
  obtain ⟨a,ha⟩ := exists_local
  obtain ⟨v,hv,he⟩ := primal_bound (m:=K+2) (by omega)
  let t := weight a (K+1) (K+2)
  have ht : 0<t := ha.diagonal_pos (K+1)
  refine (linear_iff ha).mpr ⟨fun g => t * v g, by change t * v (K+2) = t; rw [hv,mul_one], ?_⟩
  intro n
  have hb : |∑ g ∈ Icc 1 (K+2), v g * w g n| ≤
      1 / (2^(K+2).primeFactors.card * ((K+2).totient:ℝ)) := by
    obtain ⟨p,hp,hper⟩ := row_periodic (K+2) v
    exact (congrArg abs (hper n).symm).trans_le (he (n+p) (by omega))
  simp only [mul_assoc,← mul_sum,abs_mul,abs_of_pos ht]
  rw [ha.best_eq]
  simpa only [mul_one_div] using mul_le_mul_of_nonneg_left hb ht.le

theorem UsesRows.not_little (hu : UsesRows K U) :
    ¬ relError U =o[atTop] (fun n => x n ^ (K+1)) := by
  intro he
  apply not_le.mpr (bestConstant_pos K)
  apply hu.lower
  intro r hr
  exact (he.tendsto_div_nhds_zero.eventually (gt_mem_nhds hr)).mono fun _ h => le_of_lt h

theorem series_minimum (K : ℕ) (P : ℕ → ℕ → ℝ)
    (hp : P=partitionPart ∨ P=Deep.elementary (K+1))
    (h : AtMost K (Deep.series (K+1) P) c) : bestConstant K ≤ c :=
  (series_usesRows K P hp).lower h

end
end A002956.Power
