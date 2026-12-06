import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.Analysis.SpecialFunctions.Exp

namespace A002956.Circle
open Filter Topology Finset
noncomputable section

def P (z : ℂ) := ∏' j : ℕ, (1 - Complex.exp (-((j:ℂ)+1) * z))⁻¹
def partialP (N : ℕ) (z : ℂ) :=
  ∏ j ∈ range N, (1 - Complex.exp (-((j:ℂ)+1) * z))⁻¹

def logD (z : ℂ) := ∑' j : ℕ, Complex.log (1 - Complex.exp (-((j:ℂ)+1) * z))

theorem norm_euler_term (z : ℂ) (j : ℕ) :
    ‖Complex.exp (-((j:ℂ)+1) * z)‖ = Real.exp (-z.re) * Real.exp (-z.re)^j := by
  rw [Complex.norm_exp,←Real.exp_nat_mul,←Real.exp_add]
  congr 1
  simp [Complex.mul_re]
  ring

theorem euler_norm_lt {z : ℂ} (hz : 0 < z.re) (j : ℕ) :
    ‖Complex.exp (-((j:ℂ)+1) * z)‖ < 1 := by
  rw [norm_euler_term]
  have h := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hz)
  exact (mul_le_of_le_one_right (Real.exp_pos _).le
    (pow_le_one₀ (Real.exp_pos _).le h.le)).trans_lt h

theorem euler_ne {z : ℂ} (hz : 0 < z.re) (j : ℕ) :
    1 - Complex.exp (-((j:ℂ)+1) * z) ≠ 0 := by
  intro h
  have ht := euler_norm_lt hz j
  rw [← sub_eq_zero.mp h,norm_one] at ht
  exact lt_irrefl _ ht

theorem summable_logD {z : ℂ} (hz : 0 < z.re) :
    Summable (fun j : ℕ => Complex.log (1 - Complex.exp (-((j:ℂ)+1) * z))) := by
  simp only [sub_eq_add_neg]
  apply Complex.summable_log_one_add_of_summable
  apply Summable.neg
  apply Summable.of_norm
  simp only [norm_euler_term]
  exact (summable_geometric_of_lt_one (Real.exp_pos _).le
    (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hz))).mul_left _

theorem hasProd_P {z : ℂ} (hz : 0 < z.re) :
    HasProd (fun j : ℕ => (1 - Complex.exp (-((j:ℂ)+1) * z))⁻¹)
      (Complex.exp (-logD z)) := by
  have h : HasProd (fun j : ℕ => 1 - Complex.exp (-((j:ℂ)+1) * z)) (Complex.exp (logD z)) :=
    Complex.hasProd_of_hasSum_log (euler_ne hz) (summable_logD hz).hasSum
  rw [Complex.exp_neg]
  unfold HasProd at h ⊢
  simp only [Finset.prod_inv_distrib]
  exact h.inv₀ (Complex.exp_ne_zero _)

theorem P_eq_exp {z : ℂ} (hz : 0 < z.re) : P z = Complex.exp (-logD z) :=
  (hasProd_P hz).tprod_eq

theorem P_ne_zero {z : ℂ} (hz : 0 < z.re) : P z ≠ 0 :=
  (P_eq_exp hz).symm ▸ Complex.exp_ne_zero _

theorem multipliable_P {z : ℂ} (hz : 0 < z.re) :
    Multipliable (fun j : ℕ => (1 - Complex.exp (-((j:ℂ)+1) * z))⁻¹) :=
  ⟨_,hasProd_P hz⟩

theorem tendsto_partialP {z : ℂ} (hz : 0 < z.re) :
    Tendsto (fun n => partialP n z) atTop (𝓝 (P z)) :=
  (multipliable_P hz).hasProd.tendsto_prod_nat

end
end A002956.Circle
