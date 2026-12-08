import A002956.ShearHorner
import A002956.ShearSeries

/-! Mark the second terms of the factors 1−z^w to obtain a signed
sum of individual monomials indexed by a finite type. -/
namespace A002956.Shear
open Finset
open scoped Classical
noncomputable section

variable {g b : ℕ}
abbrev Mark (g b : ℕ) := Idx g b → Bool
abbrev Choice (g b : ℕ) := Ticket g b × Mark g b

def copies (x : Pos g b) (m : Mark g b) (i : Idx g b) : ℕ :=
  (x i).val + (m i).toNat

def factor (x : Pos g b) (i : Idx g b) (e : Bool) : ℤ :=
  if e then (if (x i).val < b/(i.1.val+1) then -1 else 0) else 1

def sign (w : Choice g b) := ∏ i, factor w.1.1 i (w.2 i)
def mass (w : Choice g b) := ∑ i, (i.1.val+1)*copies w.1.1 w.2 i
def shift (w : Choice g b) : ℤ := b - (mass w : ℤ)

variable {R : Type*} [CommRing R] (z : R)
private theorem wt_mark (x : Pos g b) (i : Idx g b) :
    wt z i (x i).val =
      ∑ e : Bool, (factor x i e : R) * z ^ ((i.1.val+1)*((x i).val+e.toNat)) := by
  simp only [wt,Cubic.wt,Fintype.sum_bool,factor, Bool.toNat_true,Bool.toNat_false,
    Nat.add_zero,Nat.mul_succ,pow_add]
  split <;> simp
  ring

private theorem expand (v : Ticket g b) :
    weight z v.1 = ∑ m : Mark g b, (sign (v,m):R) * z ^ mass (v,m) := by
  simp only [weight, wt_mark]
  rw [Fintype.prod_sum]
  apply sum_congr rfl
  intro m _
  simp only [prod_mul_distrib,← Finset.prod_pow_eq_pow_sum, sign, Int.cast_prod, mass,copies]

theorem horner_signed [NeZero g] (b : ℕ) :
    Cubic.horner z (Transfer.rowPoly g b) =
      ∑ w : Choice g b, (sign w : R) * z ^ mass w := by
  rw [Fintype.sum_prod_type]
  simp_rw [← expand]
  rw [Fintype.sum_sigma, horner_row]
  apply sum_congr rfl
  intro x _
  simp [Nat.card_eq_fintype_card, nsmul_eq_mul,mul_comm]

theorem neg_pow (n : ℕ) :
    PowerSeries.binomialSeries ℤ (-1 : ℤ) ^ n = PowerSeries.binomialSeries ℤ (-(n:ℤ)) := by
  induction n with
  | zero => simpa using (PowerSeries.binomialSeries_nat (A:=ℤ) 0).symm
  | succ n ih => rw [pow_succ,ih,← PowerSeries.binomialSeries_add, Nat.cast_succ,neg_add]

open PowerSeries

theorem signed_defect [NeZero g] (b : ℕ) :
    Deep.defectTerm g b =
      ∑ w : Choice g b, C ℤ (sign w) * binomialSeries ℤ (shift w) := by
  rw [defect_expand,horner_signed,mul_sum]
  refine sum_congr rfl fun w _ => ?_
  rw [neg_pow,shift,sub_eq_add_neg,binomialSeries_add]
  simp [mul_left_comm]

theorem signed_moment [NeZero g] (b j : ℕ) :
    (↑(j+1:ℕ) : ℤ) * PowerSeries.coeff ℤ (j+1) (Deep.defectTerm g b) =
      ∑ w : Choice g b, shift w * (sign w * Ring.choose (shift w-1) j) := by
  rw [signed_defect,map_sum,mul_sum]
  refine sum_congr rfl fun w _ => ?_
  rw [coeff_C_mul,mul_left_comm,coeff_move,mul_left_comm]

end
end A002956.Shear
