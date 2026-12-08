import A002956.DeepExpansion
import A002956.PowerUniqueness
import A002956.PowerShape

namespace A002956.Power
noncomputable section

/-- The degree-d forward-difference sum normalized by the partition scale. -/
def localValue (g d q : ℕ) :=
  (q:ℝ)^(colorOrder g+1) / Descent.Z (g*q) *
    ∑ j ∈ Finset.range (d+1), (Deep.coeff g j : ℝ)*delta (partitionPart g) j q

end
end A002956.Power

namespace A002956.Power
noncomputable section

/-- Fix the finite row at its original depth L while probing its
asymptotic expansion to a separately specified order. -/
def frozen (P : ℕ → ℕ → ℝ) (L g q : ℕ) :=
  (q:ℝ)^(colorOrder g+1)/Descent.Z (g*q) *
    ∑ j ∈ Finset.range ((L-g)/2+1), (Deep.coeff g j : ℝ)*delta (P g) j q

end
end A002956.Power

namespace A002956.Power
open Filter Topology Asymptotics Descent Deep Deep.Unsum Finset
noncomputable section

def prefactor (g q : ℕ) := (q:ℝ)^(colorOrder g+1) / Z (g*q)

private theorem cancel_scale {q : ℕ} (hq : 0<q) (g k : ℕ) :
    prefactor g q * W g k q = (1/Real.sqrt q)^k := by
  induction k with
  | zero =>
    have hp : (0:ℝ)<q := by exact_mod_cast hq
    have hz := zpos (g*q)
    have hr := Real.rpow_pos_of_pos hp (colorOrder g)
    simp only [prefactor,W,Unsum.order,Nat.cast_zero,zero_div,add_zero,Real.rpow_add hp,
      Real.rpow_one,pow_zero]
    field_simp
  | succ k ih =>
    rw [W_succ g k hq, ←mul_div_assoc,ih,pow_succ,mul_one_div]

theorem normalize_rate {g k : ℕ} (hg : 0<g) {f : ℕ → ℝ}
    (hf : f =O[atTop] unitRate g k) :
    (fun q => prefactor g q * f q) =O[atTop] (fun q : ℕ => (1/Real.sqrt q)^k) := by
  obtain ⟨l,u,hl,hu,h⟩ := Unsum.compare hg
  have hs : unitRate g k =O[atTop] W g k := by
    refine isBigO_iff.mpr ⟨u,?_⟩
    filter_upwards [h,eventually_gt_atTop (0:ℕ)] with q he hq
    rw [Real.norm_of_nonneg (show 0≤unitRate g k q by unfold unitRate partitionPart; positivity),
      Real.norm_of_nonneg (W_pos g k hq).le]
    exact (he k).2
  apply ((isBigO_refl (prefactor g) atTop).mul (hf.trans hs)).congr' Filter.EventuallyEq.rfl
  filter_upwards [eventually_gt_atTop (0:ℕ)] with q hq using cancel_scale hq g k

theorem local_consistency {g : ℕ} (hg : 0<g) (d e : ℕ) (hde : d≤e) :
    (fun q => localValue g e q - localValue g d q) =O[atTop]
      (fun q : ℕ => (1/Real.sqrt q)^(d+1)) := by
  induction e,hde using Nat.le_induction with
  | base =>
    simp only [sub_self]
    exact isBigO_zero _ _
  | succ e he ih =>
    have hb : delta (partitionPart g) (e+1) =O[atTop] unitRate g (e+1) := by
      simpa only [Int.add_zero,Int.toNat_natCast] using local_diff hg (e+1) 0
    have h := normalize_rate hg (((hb.trans (unit_mono g (Nat.succ_le_succ he))).const_mul_left
      (coeff g (e+1):ℝ)))
    apply (h.add ih).congr' _ Filter.EventuallyEq.rfl
    filter_upwards with q
    unfold localValue prefactor
    rw [sum_range_succ _ (e+1)]
    ring

theorem local_limit {g : ℕ} (hg : 0<g) :
    Tendsto (localValue g 0) atTop (𝓝 ((Deep.coeff g 0:ℝ)*Leading.amplitude g)) := by
  apply ((partition_amplitude hg).const_mul (Deep.coeff g 0:ℝ)).congr'
  filter_upwards [eventually_gt_atTop (0:ℕ)] with q hq
  simp only [localValue,Nat.zero_add,sum_range_one,delta,Real.rpow_add (by positivity : (0:ℝ)<q),Real.rpow_one]
  ring

end
end A002956.Power

namespace A002956.Power
open Filter Topology Asymptotics Descent Deep Finset
noncomputable section

/-- The normalized partition at any fixed nonnegative shift has a Taylor
expansion to any prescribed order in the inverse square root. -/
theorem shifted_fit {g : ℕ} (hg : 0<g) (d s : ℕ) :
    ∃ a, Fit (fun q => prefactor g q * partitionPart g (q+s)) a d := by
  obtain ⟨a,ha⟩ := taylor hg d s
  have h := normalize_rate hg (replace_shift (d:=d) hg s)
  refine ⟨a,(h.add ha).congr' ?_ Filter.EventuallyEq.rfl⟩
  filter_upwards [shape_eq hg d s] with q he
  unfold prefactor
  rw [mul_sub,he,sub_add_sub_cancel]

/-- Form the differences at shifted arguments before collecting coefficients. -/
theorem difference_fit {g : ℕ} (hg : 0<g) (d j s : ℕ) :
    ∃ a, Fit (fun q => prefactor g q * delta (partitionPart g) j (q+s)) a d :=
  fit_differences (shifted_fit hg d) j s

theorem local_fit {g : ℕ} (hg : 0<g) (d : ℕ) :
    ∃ a, Fit (localValue g d) a d :=
  fit_linear_combination (p:=prefactor g) (f:=delta (partitionPart g))
    (range (d+1)) (fun j => (coeff g j : ℝ)) (fun j => difference_fit hg d j 0)

/-- For a fixed color count, the same coefficient sequence works at every
depth even though increasing depth also adds new forward differences. -/
theorem local_expansion {g : ℕ} (hg : 0<g) :
    ∃ a : ℕ → ℝ, ∀ d, Fit (localValue g d) a d :=
  coherent_family (local_fit hg) (local_consistency hg)

theorem local_constant {g : ℕ} (hg : 0<g) {a : ℕ → ℝ}
    (h : ∀ d, Fit (localValue g d) a d) :
    a 0 = (Deep.coeff g 0:ℝ)*Leading.amplitude g :=
  (h 0).coeff_zero (local_limit hg)

end
end A002956.Power

namespace A002956.Power
open Filter Asymptotics Deep Finset
noncomputable section

/-- The depth of the elementary approximation is fixed, while the
Taylor expansion of its normalized analytic factor can be taken further. -/
theorem elementary_shift_fit {g : ℕ} (hg : 0<g) (L d s : ℕ) :
    ∃ a, Fit (fun q => prefactor g q * elementary L g (q+s)) a d := by
  obtain ⟨a,_,ha⟩ := analytic_taylor (shape_analytic hg ((L-g)/2) s)
  refine ⟨a,(ha d).congr' ?_ Filter.EventuallyEq.rfl⟩
  filter_upwards [shape_eq hg ((L-g)/2) s] with q he
  simp only [prefactor,elementary,he]

theorem elementary_difference_fit {g : ℕ} (hg : 0<g) (L d j s : ℕ) :
    ∃ a, Fit (fun q => prefactor g q * delta (elementary L g) j (q+s)) a d :=
  fit_differences (elementary_shift_fit hg L d) j s

theorem frozen_fit {P : ℕ → ℕ → ℝ} {g d : ℕ} (L : ℕ)
    (hfit : ∀ j, ∃ a, Fit (fun q => prefactor g q * delta (P g) j q) a d) :
    ∃ b, Fit (frozen P L g) b d :=
  fit_linear_combination (p:=prefactor g) (f:=delta (P g))
    (range ((L-g)/2+1)) (fun j => (coeff g j : ℝ)) hfit

theorem frozen_partition {g : ℕ} (hg : 0<g) (L d : ℕ) :
    ∃ b, Fit (frozen partitionPart L g) b d :=
  frozen_fit L (fun j => difference_fit hg d j 0)

theorem frozen_elementary {g : ℕ} (hg : 0<g) (L d : ℕ) :
    ∃ b, Fit (frozen (elementary L) L g) b d :=
  frozen_fit L (fun j => elementary_difference_fit hg L d j 0)

end
end A002956.Power
