import EvenTransfer
import A002956.DeepExpansion

/-! # Transfer to both counting approximations

The operator used below is exactly the normalized h-step forward difference.
We apply the polynomial congruence to the partition row, then use the
fixed-shift estimate for the change of basis to elementary functions. -/

namespace A002956.EvenStep
open Polynomial Finset Filter Asymptotics
noncomputable section

abbrev Op := Module.End ℚ (ℕ → ℝ)

def shift (h : ℕ) : Op where
  toFun f q := f (q+h)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def act : ℚ[X] →ₐ[ℚ] Op := aeval (shift 1 - 1)

theorem shift_pow (h : ℕ) : shift 1 ^ h = shift h := by
  induction h with
  | zero => rw [pow_zero]; rfl
  | succ h ih =>
    rw [pow_succ,ih]
    ext f q
    change f (q+h+1) = f (q+(h+1))
    rw [Nat.add_assoc]

theorem act_W (h : ℕ) (f : ℕ → ℝ) (q : ℕ) :
    act (W h) f q = (f (q+h)-f q) / (h:ℝ) := by
  rw [act,W,map_mul,aeval_C,map_sub,map_pow,map_add,aeval_X,map_one,
    sub_add_cancel,shift_pow,Module.End.mul_apply,Module.algebraMap_end_apply,
    Pi.smul_apply,Rat.smul_def,LinearMap.sub_apply,Pi.sub_apply,Module.End.one_apply]
  simp [shift,div_eq_mul_inv,mul_comm]

theorem act_Xpow (j : ℕ) (f : ℕ → ℝ) : act (X^j) f = delta f j := by
  induction j with
  | zero => rw [pow_zero,map_one]; rfl
  | succ j ih =>
    rw [pow_succ',map_mul,Module.End.mul_apply,ih,act,aeval_X]
    rfl

theorem act_monomial (a : ℚ) (j : ℕ) (f : ℕ → ℝ) (q : ℕ) :
    act (C a * X^j) f q = (a:ℝ) * delta f j q := by
  rw [map_mul,Module.End.mul_apply,act_Xpow,act,aeval_C,
    Module.algebraMap_end_apply,Pi.smul_apply,Rat.smul_def]

theorem act_trunc (c : ℕ → ℚ) (d : ℕ) (f : ℕ → ℝ) (q : ℕ) :
    act (trunc c d) f q = ∑ j ∈ range (d+1), (c j:ℝ) * delta f j q := by
  rw [trunc,map_sum,LinearMap.sum_apply,sum_apply]
  exact sum_congr rfl fun j _ => act_monomial _ _ _ _

def stencil (h : ℕ) (c : ℕ → ℚ) (d : ℕ) := (trunc (coeff h c) d).comp (W h)

theorem act_stencil (h : ℕ) (c : ℕ → ℚ) (d : ℕ) (f : ℕ → ℝ) (q : ℕ) :
    act (stencil h c d) f q =
      ∑ j ∈ range (d+1), (coeff h c j:ℝ) * ((act (W h))^j) f q := by
  rw [act,stencil,aeval_comp,trunc,map_sum,LinearMap.sum_apply,sum_apply]
  apply sum_congr rfl
  intro j _
  rw [map_mul,aeval_C,map_pow,Module.End.mul_apply,Module.algebraMap_end_apply,
    Pi.smul_apply,Rat.smul_def]
  rw [aeval_X]

variable {g L d : ℕ} {h : ℕ → ℕ}

theorem partition_tail (hg : 0 < g) (hd : L ≤ g-1+2*d) (p : ℚ[X]) :
    Deep.weight g (act (X^d * p) (partitionPart g)) =O[atTop] Deep.err L := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    refine (hp.add hq).congr_left fun n => ?_
    simp only [mul_add,map_add,LinearMap.add_apply,Deep.weight,Pi.add_apply]
    split <;> simp [mul_add]
  | monomial j a =>
    have hb : delta (partitionPart g) (d+j) =O[atTop] Deep.unitRate g (d+j) := by
      simpa only [Int.add_zero,Int.toNat_natCast] using Deep.local_diff hg (d+j) 0
    rw [←C_mul_X_pow_eq_monomial,mul_left_comm,←pow_add]
    apply (Deep.weight_rate hg (by omega : L ≤ g-1+2*(d+j)) (hb.const_mul_left (a:ℝ))).congr_left
    intro n
    simp only [Deep.weight,act_monomial]

theorem elementary_switch (hg : 0 < g) (hd : L ≤ g-1+2*(d+1)) (p : ℚ[X]) :
    (fun n => Deep.weight g (act p (partitionPart g)) n -
       Deep.weight g (act p (Deep.basis g d)) n) =O[atTop] Deep.err L := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    refine (hp.add hq).congr_left fun n => ?_
    simp only [map_add,LinearMap.add_apply,Deep.weight,Pi.add_apply]
    split <;> ring
  | monomial j a =>
    rw [←C_mul_X_pow_eq_monomial]
    refine ((Deep.replace_rate hg hd j).const_mul_left (a:ℝ)).congr_left fun n => ?_
    simp only [Deep.weight,act_monomial,weightedError,Nat.add_zero]
    split <;> ring

def row (h : ℕ → ℕ) (L : ℕ) (P : ℕ → ℕ → ℝ) (g : ℕ) :=
  Deep.weight g (act (stencil (h g) (Deep.coeff g) ((L-g)/2)) (P g))

def series (h : ℕ → ℕ) (L : ℕ) (P : ℕ → ℕ → ℝ) (n : ℕ) :=
  ∑ g ∈ Icc 1 L, row h L P g n

theorem row_transfer (hh : 0 < h g) (hg : 0 < g) (L : ℕ) :
    (fun n => Deep.row L partitionPart g n - row h L partitionPart g n) =O[atTop] Deep.err L := by
  obtain ⟨p,hp⟩ := transfer hh (Deep.coeff g) ((L-g)/2)
  have hb := partition_tail hg (by omega : L ≤ g-1+2*((L-g)/2+1)) p
  rw [←hp,map_sub] at hb
  refine hb.congr_left fun n => ?_
  simp only [Deep.row,row,stencil,Deep.weight,LinearMap.sub_apply,Pi.sub_apply,act_trunc]
  split <;> ring

/-- Both formulas at order K=L−1, including all kernel and defect terms,
with any positive integer spacing in each row. -/
theorem expansion (hh : ∀ g : ℕ, 0 < g → 0 < h g) (hL : 0 < L) :
    (fun n => actual n - series h L partitionPart n) =O[atTop] Deep.err L ∧
    (fun n => actual n - series h L (Deep.elementary L) n) =O[atTop] Deep.err L := by
  have ht := IsBigO.sum (s:=Icc 1 L) fun g hg => row_transfer (h:=h) (hh g (mem_Icc.mp hg).1) (mem_Icc.mp hg).1 L
  have hp : (fun n => actual n - series h L partitionPart n) =O[atTop] Deep.err L := by
    simpa only [series,Deep.series,sum_sub_distrib,sub_add_sub_cancel] using
      (Deep.expansion _ hL).1.add ht
  refine ⟨hp,?_⟩
  have hs := IsBigO.sum (s:=Icc 1 L) fun g hg =>
    elementary_switch (mem_Icc.mp hg).1 (by omega : L ≤ g-1+2*((L-g)/2+1))
      (stencil (h g) (Deep.coeff g) ((L-g)/2))
  simpa only [series,row,Deep.elementary,sum_sub_distrib,sub_add_sub_cancel] using hp.add hs

end
end A002956.EvenStep
