import SharpFloor
import Assemble

/-! # The linear recovery error in every degree

The latest row of the expansion gives an exact linear minimax error,
even at degrees where nonlinear recovery has zero loss. Its exponential
type is a lower bound for that of the full coefficient norm. -/
namespace A002956.Joint
open Filter Real Minimax.A002956Result
open scoped Topology
noncomputable section

/-- The sharp linear error with all earlier rows and without row `s+1`. -/
def linearFloor (s : ℕ) : ℝ :=
  diag s * ((1/((s+1).totient:ℝ)) / 2^(s+1).primeFactors.card)

/-- Prefix specialization of the all-design linear recovery theorem. -/
theorem linearFloor_minimum (s : ℕ) :
    IsLeast {r | ∃ u, AsymptoticMinimax.Uses atTop scales s u
        (fun _ => Minimax.Arithmetic.dict.Linear (Set.Icc 1 s)) ∧
      AsymptoticMinimax.AtMost atTop (scales s) Power.normalized u r}
      (linearFloor s) :=
  Minimax.A002956Result.linear (s := s) (S := Set.Icc 1 s) (by simp) (by simp)
    (fun _ hg hgs => ⟨hg,hgs⟩)

theorem linearFloor_pos (s : ℕ) : 0 < linearFloor s := by
  have hd := diag_pos s
  have ht : 0 < ((s+1).totient:ℝ) := by exact_mod_cast Nat.totient_pos.mpr (Nat.succ_pos s)
  unfold linearFloor
  positivity

private def linearGap (m : ℕ) : ℝ := 2 / ((m.totient:ℝ) * 2^m.primeFactors.card)

private theorem linearGap_bounds (m : ℕ) (hm : 1 < m) :
    1 ≤ (m:ℝ) * m * linearGap m ∧ linearGap m ≤ 1 := by
  have hp : 0 < m := by omega
  have ht : 1 ≤ (m.totient:ℝ) := by exact_mod_cast Nat.totient_pos.mpr hp
  have hω : (2:ℝ) ≤ 2^m.primeFactors.card := by
    have hc := Finset.card_pos.mpr (Nat.nonempty_primeFactors.mpr hm)
    simpa only [pow_one] using pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hc
  have hprod : 2^m.primeFactors.card ≤ m :=
    (Finset.pow_card_le_prod m.primeFactors (fun p : ℕ => p) 2
      (fun _ h => (Nat.prime_of_mem_primeFactors h).two_le)).trans
        (Nat.le_of_dvd hp (Nat.prod_primeFactors_dvd m))
  have hden : 2 ≤ (m.totient:ℝ) * 2^m.primeFactors.card :=
    hω.trans (le_mul_of_one_le_left (by positivity) ht)
  unfold linearGap
  constructor
  · rw [← mul_div_assoc, le_div_iff₀ (by linarith only [hden]), one_mul]
    apply le_trans _ (le_mul_of_one_le_right (by positivity) (by norm_num : (1:ℝ) ≤ 2))
    exact mul_le_mul (by exact_mod_cast Nat.totient_le m) (by exact_mod_cast hprod)
      (by positivity) (by positivity)
  · exact (div_le_one (by linarith only [hden])).mpr hden

/-- Unlike the nonlinear loss, this limit uses every degree. -/
theorem linear_root :
    Tendsto (fun s : ℕ => linearFloor s ^ ((s:ℝ)⁻¹) / √(s:ℝ)) atTop
      (𝓝 ((24:ℝ)^(-1/4:ℝ))) := by
  refine (diagonal_root linearGap linearGap_bounds).congr' (Eventually.of_forall fun s => ?_)
  have he : diag s * linearGap (s+1) / 2 = linearFloor s := by
    rw [linearGap,linearFloor,div_mul_eq_div_div]
    ring
  rw [he]

/-- Uniform norm on the positive integer inputs of the counting problem. -/
def coefficientNorm (s : ℕ) : ℝ := ⨆ n : ℕ, |Power.C Minimax.A002956Result.rows s (n+1)|

private def ceilingConstant : ℝ := 2 * (24 * 72000^2 * 16 * 9)

private theorem coefficient_upper (s n : ℕ) :
    |Power.C Minimax.A002956Result.rows s (n+1)| ≤ (ceilingConstant * √(s:ℝ))^s := by
  by_cases hs : s = 0
  · simp [hs,local_rows.C_zero]
  apply ((Power.Gevrey.exact_order (Nat.pos_of_ne_zero hs)).2 (n+1)).trans
  rw [mul_pow ceilingConstant,ceilingConstant]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply le_of_sq_le_sq _ (by positivity)
  rw [Real.sq_sqrt (by positivity),pow_right_comm,Real.sq_sqrt (by positivity)]
  exact_mod_cast Nat.factorial_le_pow s

theorem coefficient_le_norm (s : ℕ) {n : ℕ} (hn : 0 < n) :
    |Power.C Minimax.A002956Result.rows s n| ≤ coefficientNorm s := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  exact le_ciSup (f := fun n : ℕ => |Power.C Minimax.A002956Result.rows s (n+1)|)
    ⟨_,by rintro _ ⟨k,rfl⟩; exact coefficient_upper s k⟩ j

/-- Testing only divisors of the newest row already proves this inequality. -/
theorem linearFloor_le_coefficientNorm (s : ℕ) : linearFloor s ≤ coefficientNorm s := by
  obtain ⟨d,hd,h⟩ := GevreyLower.coefficient_witness s
  rw [← diagonal_closed] at h
  exact h.trans (coefficient_le_norm s (Nat.pos_of_dvd_of_pos hd (Nat.succ_pos s)))

/-- A lower bound for the coefficient type, with no assertion of an upper
bound of the same constant. -/
theorem coefficient_root_liminf :
    (24:ℝ)^(-1/4:ℝ) ≤
      liminf (fun s : ℕ => coefficientNorm s ^ ((s:ℝ)⁻¹) / √(s:ℝ)) atTop := by
  rw [← linear_root.liminf_eq]
  refine liminf_le_liminf (Eventually.of_forall fun s => ?_) linear_root.isBoundedUnder_ge
    (isCoboundedUnder_ge_of_eventually_le atTop (x := ceilingConstant) ?_)
  · exact div_le_div_of_nonneg_right
      (Real.rpow_le_rpow (linearFloor_pos s).le (linearFloor_le_coefficientNorm s)
        (by positivity)) (by positivity)
  · filter_upwards [eventually_gt_atTop 0] with s hs
    have hc : 0 < ceilingConstant := by unfold ceilingConstant; positivity
    have hn : 0 ≤ coefficientNorm s := (linearFloor_pos s).le.trans (linearFloor_le_coefficientNorm s)
    apply (div_le_iff₀ (by positivity : 0 < √(s:ℝ))).mpr
    apply (Real.rpow_le_rpow hn (ciSup_le (coefficient_upper s)) (by positivity : 0 ≤ (s:ℝ)⁻¹)).trans
    exact (Real.pow_rpow_inv_natCast (by positivity) hs.ne').le

end
end A002956.Joint
