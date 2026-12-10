import FloorGrowth
import KernelGrowth
import Degree

/-! # Exact exponential type of the first unavoidable coefficient

Elementary losses from the totient gap and the number of zero-sum-free
multisets disappear after taking the degree-th root. -/
namespace A002956.Joint
open Filter Real
open scoped Topology
noncomputable section

private theorem ratio_succ :
    Tendsto (fun s : ℕ => √((s+1:ℕ):ℝ) / √(s:ℝ)) atTop (𝓝 1) := by
  have h := (tendsto_natCast_atTop_atTop (R := ℝ)).inv_tendsto_atTop
  have h' := (h.const_add 1).sqrt
  rw [add_zero, Real.sqrt_one] at h'
  refine h'.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with s hs
  rw [← sqrt_div (by positivity)]
  congr 1
  push_cast
  field_simp

private theorem exp_root (A : ℝ) :
    Tendsto (fun s : ℕ => exp (A * √((s+1:ℕ):ℝ)) ^ ((s:ℝ)⁻¹)) atTop (𝓝 1) := by
  have ht : Tendsto (fun s : ℕ => √(s:ℝ)) atTop atTop := by
    simp only [sqrt_eq_rpow]
    exact (tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/2)).comp tendsto_natCast_atTop_atTop
  have h := ((ratio_succ.mul ht.inv_tendsto_atTop).const_mul A).rexp
  rw [mul_zero,mul_zero,exp_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with s hs
  change exp (A * (√((s+1:ℕ):ℝ) / √(s:ℝ) * (√(s:ℝ))⁻¹)) = _
  rw [← exp_mul,div_eq_mul_inv, show
    √((s+1:ℕ):ℝ) * (√(s:ℝ))⁻¹ * (√(s:ℝ))⁻¹ =
      √((s+1:ℕ):ℝ) * (s:ℝ)⁻¹ by
    rw [mul_assoc,← sq,inv_pow,sq_sqrt (by positivity)],mul_assoc]

private theorem root_factor {F : ℕ → ℝ} {C : ℝ}
    (hb : ∀ s : ℕ, 0 < s → exp (-5 * √((s+1:ℕ):ℝ)) ≤ F s ∧
      F s ≤ exp (C * √((s+1:ℕ):ℝ))) :
    Tendsto (fun s : ℕ => F s ^ ((s:ℝ)⁻¹)) atTop (𝓝 1) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (exp_root (-5)) (exp_root C) ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with s hs
    exact Real.rpow_le_rpow (exp_pos _).le (hb s hs).1 (by positivity)
  · filter_upwards [eventually_gt_atTop 0] with s hs
    exact Real.rpow_le_rpow ((exp_pos _).le.trans (hb s hs).1) (hb s hs).2 (by positivity)

private theorem factor_bounds {m t N C : ℝ} (hm : 1 ≤ m) (ht : 1 ≤ m * m * t)
    (ht' : t ≤ 1) (hn : 1 ≤ N) (hn' : N ≤ exp (C * √m)) :
    exp (-5 * √m) ≤ √m * N * t / 2 ∧
      √m * N * t / 2 ≤ exp ((C+1) * √m) := by
  have hm' : 0 < m := lt_of_lt_of_le zero_lt_one hm
  have hx := one_le_sqrt.mpr hm
  have hx' : √m ≤ exp (√m) := by linarith [add_one_le_exp (√m)]
  have ht0 : 0 ≤ t := nonneg_of_mul_nonneg_right ((zero_le_one).trans ht) (by positivity)
  have hn0 := zero_le_one.trans hn
  constructor
  · have he : 2 * (m * m) ≤ exp (5 * √m) := by
      have h2 : 2 ≤ exp (√m) := by linarith [add_one_le_exp (√m)]
      have h3 : m ≤ exp (2 * √m) := by
        rw [two_mul,exp_add,← sq]
        exact (sq_sqrt hm'.le).symm.le.trans (pow_le_pow_left₀ (sqrt_nonneg _) hx' _)
      rw [show 5 * √m = √m + (2 * √m + 2 * √m) by ring, exp_add,exp_add]
      exact mul_le_mul h2 (mul_self_le_mul_self hm'.le h3) (by positivity) (by positivity)
    rw [neg_mul,exp_neg,inv_eq_one_div]
    calc
      _ ≤ 1 / (2 * (m * m)) := one_div_le_one_div_of_le (by positivity) he
      _ ≤ t / 2 := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        linarith only [ht]
      _ ≤ _ := by
        apply div_le_div_of_nonneg_right _ (by norm_num)
        exact le_mul_of_one_le_left ht0 (one_le_mul_of_one_le_of_one_le hx hn)
  · rw [add_mul,one_mul,exp_add,mul_comm (exp _)]
    exact (div_le_self (by positivity) (by norm_num : (1:ℝ) ≤ 2)).trans
      ((mul_le_of_le_one_right (by positivity) ht').trans
        (mul_le_mul hx' hn' hn0 (exp_pos _).le))

open Minimax.A002956Result

private def factor (t : ℕ → ℝ) (m : ℕ) : ℝ :=
  √(m:ℝ) * (Nat.card {v : Counts m // ZeroFree v} : ℝ) * t m / 2

private theorem diagonal_factor (t : ℕ → ℝ) (s : ℕ) :
    diag s * t (s+1) / 2 = (√((s+1:ℕ):ℝ) * (24:ℝ)^(-1/4:ℝ))^s * factor t (s+1) := by
  have hm : (0:ℝ) < ((s+1:ℕ):ℝ) := by positivity
  rw [diagonal_closed, factor, mul_pow,
    show ((s+1:ℕ):ℝ) / 2 = 1/2 * (s:ℝ) + 1/2 by push_cast; ring,
    Real.rpow_add hm,Real.rpow_mul_natCast hm.le,← Real.sqrt_eq_rpow,
    show -colorOrder (s+1) = (-1/4:ℝ) * (s:ℝ) by unfold colorOrder; push_cast; ring,
    Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 24)]
  ring

/-- The diagonal has the same exponential type for any row gap between
`1/m²` and `1`. This covers both the nonlinear and the linear recovery loss. -/
theorem diagonal_root (t : ℕ → ℝ)
    (ht : ∀ m : ℕ, 1 < m → 1 ≤ (m:ℝ) * m * t m ∧ t m ≤ 1) :
    Tendsto (fun s : ℕ => (diag s * t (s+1) / 2) ^ ((s:ℝ)⁻¹) / √(s:ℝ)) atTop
      (𝓝 ((24:ℝ)^(-1/4:ℝ))) := by
  obtain ⟨C,_,hC⟩ := Correction.kernel_growth
  have hb (s : ℕ) (hs : 0 < s) :
      exp (-5 * √((s+1:ℕ):ℝ)) ≤ factor t (s+1) ∧
      factor t (s+1) ≤ exp ((C+1) * √((s+1:ℕ):ℝ)) := by
    have hn : (1:ℝ) ≤ (Nat.card {v : Counts (s+1) // ZeroFree v} : ℝ) := by
      have hv : ZeroFree (0 : Counts (s+1)) :=
        fun w hw _ => le_antisymm hw (fun _ => Nat.zero_le _)
      haveI : Nonempty {v : Counts (s+1) // ZeroFree v} := ⟨⟨0,hv⟩⟩
      haveI : Finite {v : Counts (s+1) // ZeroFree v} :=
        ProfileRow.kernel_finite (Nat.succ_pos s)
      exact_mod_cast (show 1 ≤ Nat.card {v : Counts (s+1) // ZeroFree v} from Nat.card_pos)
    have ht := ht (s+1) (by omega)
    exact factor_bounds (by exact_mod_cast Nat.succ_pos s) ht.1 ht.2 hn (hC _ (Nat.succ_pos _))
  have h := (ratio_succ.mul_const ((24:ℝ)^(-1/4:ℝ))).mul
    (root_factor (F := fun s => factor t (s+1)) hb)
  rw [one_mul,mul_one] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with s hs
  have h0 := (exp_pos _).le.trans (hb s hs).1
  rw [diagonal_factor,Real.mul_rpow (by positivity) h0,
    Real.pow_rpow_inv_natCast (by positivity) hs.ne']
  ring

private theorem gap_bound {m : ℕ} (hm : 1 < m) :
    1 ≤ (m:ℝ) * m * (1/(m.totient:ℝ) - (if m.Prime then 0 else 1/(m:ℝ))) ∧
      (1/(m.totient:ℝ) - (if m.Prime then 0 else 1/(m:ℝ))) ≤ 1 := by
  have hmt : 1 ≤ (m.totient:ℝ) := by
    exact_mod_cast (Nat.totient_pos.mpr (by omega : 0 < m))
  constructor
  · rw [mul_assoc]
    apply le_trans _ (mul_le_mul_of_nonneg_left (floor_gap hm) (by positivity))
    rw [mul_one_div]
    exact (one_le_div (by linarith)).mpr (by exact_mod_cast Nat.totient_le m)
  · apply (sub_le_self _ (by split <;> positivity)).trans
    exact div_le_self (by norm_num) hmt

/-- The information floor has its own exact type, independent of
whether the next row is prime or a higher even prime power. -/
theorem sharp_root :
    Tendsto (fun s : ℕ => sharp (s+1) ^ ((s:ℝ)⁻¹) / √(s:ℝ)) atTop
      (𝓝 ((24:ℝ)^(-1/4:ℝ))) := by
  exact diagonal_root (fun m => 1/(m.totient:ℝ) - (if m.Prime then 0 else 1/(m:ℝ)))
    (fun _ hm => gap_bound hm)

theorem sharp_budget_root :
    Tendsto (fun b : ℕ => sharp (degree b + 1) ^ ((degree b:ℝ)⁻¹) / √(degree b:ℝ))
      atTop (𝓝 ((24:ℝ)^(-1/4:ℝ))) :=
  sharp_root.comp degree_top

end
end A002956.Joint
