import A002956.CircleCoeffCount
import Mathlib.Analysis.SpecialFunctions.Integrals
import Mathlib.MeasureTheory.Integral.DominatedConvergence

namespace A002956.Circle
open Finset Complex
noncomputable section

def wave (t : ℝ) (m k : ℕ) (θ : ℝ) : ℂ :=
  Complex.exp (((m:ℂ)-k) * ((t:ℂ) + θ * Complex.I))

theorem wave_integral (t : ℝ) (m k : ℕ) :
    (∫ θ : ℝ in -Real.pi..Real.pi, wave t m k θ) =
    if k=m then (2*Real.pi:ℂ) else 0 := by
  by_cases h : k=m
  · subst k
    simp only [wave,sub_self,zero_mul,Complex.exp_zero,if_true,intervalIntegral.integral_const,
      Complex.real_smul,Complex.ofReal_sub,Complex.ofReal_neg]
    ring
  rw [if_neg h]
  let c : ℂ := ((m:ℂ)-k)*I
  have hc : c ≠ 0 := mul_ne_zero (sub_ne_zero.mpr (by exact_mod_cast Ne.symm h)) I_ne_zero
  have per : Complex.exp (c * (Real.pi:ℂ)) = Complex.exp (c * ((-Real.pi:ℝ):ℂ)) := by
    have he := Complex.exp_int_mul_two_pi_mul_I ((m:ℤ)-k)
    push_cast at he
    rw [show c * (Real.pi:ℂ) = c * ((-Real.pi:ℝ):ℂ) +
      ((m:ℂ)-k) * (2*(Real.pi:ℂ)*I) by simp only [ofReal_neg,c]; ring,
      Complex.exp_add,he,mul_one]
  have split (θ : ℝ) : wave t m k θ =
      Complex.exp (((m:ℂ)-k)*t) * Complex.exp (c*θ) := by
    rw [wave,← Complex.exp_add]
    congr 1
    dsimp [c]
    ring
  simp_rw [split]
  rw [intervalIntegral.integral_const_mul,integral_exp_mul_complex hc,per,sub_self,zero_div,mul_zero]

def geoTerm (t θ : ℝ) (j : ℕ) : ℂ :=
  Complex.exp (-((j:ℂ)+1) * ((t:ℂ)+θ*Complex.I))

def truncKernel (g m N K : ℕ) (t θ : ℝ) : ℂ :=
  Complex.exp ((m:ℂ) * ((t:ℂ)+θ*I)) *
    ∏ j ∈ range N, (∑ a ∈ range (K+1), geoTerm t θ j ^ a)^g

theorem expand_partial (g m N K : ℕ) (t θ : ℝ) :
    truncKernel g m N K t θ = ∑ v : Box g N K, wave t m (boxMass v) θ := by
  let f := fun (i : Fin N × Fin g) (a : Fin (K+1)) => geoTerm t θ i.1.val ^ a.val
  have he : (∏ j ∈ range N, (∑ a ∈ range (K+1), geoTerm t θ j ^ a)^g) =
      ∏ i, ∑ a, f i a := by
    rw [Fintype.prod_prod_type,← Fin.prod_univ_eq_prod_range (fun j =>
      (∑ a ∈ range (K+1), geoTerm t θ j ^ a)^g)]
    apply prod_congr rfl
    intro i _
    simp only [f,prod_const,card_univ,Fintype.card_fin]
    rw [Fin.sum_univ_eq_sum_range (fun a => geoTerm t θ i.val ^ a)]
  rw [truncKernel,he,Fintype.prod_sum f,mul_sum]
  apply sum_congr rfl
  intro v _
  simp only [f,geoTerm,← Complex.exp_nat_mul,← Complex.exp_sum,← Complex.exp_add,wave,
    boxMass,Nat.cast_sum,Nat.cast_mul,Nat.cast_add,Nat.cast_one]
  congr 1
  rw [sub_mul,sum_mul,sub_eq_add_neg,← Finset.sum_neg_distrib]
  congr 1
  apply sum_congr rfl
  intro i _
  ring

theorem partial_integral (g m N K : ℕ) (hn : m≤N) (hk : m≤K) (t : ℝ) :
    (∫ θ : ℝ in -Real.pi..Real.pi, truncKernel g m N K t θ) =
      (2*Real.pi:ℂ) * (partitions g m:ℂ) := by
  simp_rw [expand_partial]
  rw [intervalIntegral.integral_finset_sum]
  · simp_rw [wave_integral]
    rw [← sum_filter,sum_const,nsmul_eq_mul,mul_comm,← box_count g m N K hn hk,
      Nat.card_eq_fintype_card,Fintype.card_subtype]
  · intro v _
    exact (show Continuous (wave t m (boxMass v)) by unfold wave; fun_prop).intervalIntegrable _ _

end
end A002956.Circle
