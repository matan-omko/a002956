import A002956.MainTerm
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.PSeries

namespace A002956.Polar
open Elementary LiftedParts Finset Real Filter Topology
noncomputable section

def orderI (g : ℕ) : ℝ := (g:ℝ)/2 + 1

def alpha (g : ℕ) := ((g:ℝ)+1)/2

def scale (g m : ℕ) : ℝ :=
  2*π*((g:ℝ)/T g m)^A g * exp (X g m)/Real.sqrt (2*π*X g m)

theorem elementary_eq (g m : ℕ) : elementaryPart g m = scale g m * series g (X g m) := by
  rfl

theorem lower_x {g m : ℕ} (hg : 0<g) (hm : g≤m) :
    Real.sqrt m ≤ X g m := by
  have hmg : (g:ℝ)≤m := by exact_mod_cast hm
  have hg1 : (1:ℝ)≤g := by exact_mod_cast hg
  have hT : 9*(m:ℝ)≤ T g m := by unfold T; linarith
  have hh : 9*(m:ℝ) ≤ g*T g m :=
    hT.trans (le_mul_of_one_le_left (by linarith) hg1)
  have hs := Real.sqrt_le_sqrt hh
  rw [Real.sqrt_mul (by norm_num : (0:ℝ)≤9),show Real.sqrt 9 = 3 by
    rw [show (9:ℝ)=3^2 by norm_num,Real.sqrt_sq (by norm_num)]] at hs
  unfold X
  linarith [mul_le_mul_of_nonneg_right Real.two_le_pi (Real.sqrt_nonneg ((g:ℝ)*T g m))]

theorem term_succ (g h : ℕ) (x : ℝ) :
    term g (h+1) x =
    term g h x * ((h-alpha g)*(alpha g+h+1)) / ((h+1)*(2*x)) := by
  rw [term,term,Nat.factorial_succ,Finset.prod_range_succ,pow_succ,pow_succ,Nat.cast_mul,
    Nat.cast_add,Nat.cast_one]
  unfold alpha
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring

end
end A002956.Polar
