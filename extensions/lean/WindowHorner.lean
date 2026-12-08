import WindowDefs

namespace A002956.Correction
noncomputable section
open Finset Shear Polynomial PositiveStencil
open scoped Classical
variable {g b m n : ℕ}

def testPoly (F : ℕ → ℝ) : ℝ[X] →ₗ[ℝ] ℝ :=
  Polynomial.lsum fun i => (LinearMap.id : ℝ →ₗ[ℝ] ℝ).smulRight (F i)

theorem test_mono (F : ℕ → ℝ) (a : ℝ) (i : ℕ) :
    testPoly F (C a * X^i) = a * F i := by
  simp [testPoly,C_mul_X_pow_eq_monomial]

theorem test_signed [NeZero g] (F : ℕ → ℝ) :
    testPoly F (Cubic.horner X (Transfer.rowPoly g b)) =
      ∑ w : Choice g b, (sign w : ℝ) * F (Shear.mass w) := by
  rw [horner_signed,map_sum]
  apply sum_congr rfl
  intro w _
  simpa using test_mono F (sign w:ℝ) (Shear.mass w)

theorem test_weight [NeZero g] (F : ℕ → ℝ) :
    testPoly F (Cubic.horner X (Transfer.rowPoly g b)) =
      ∑ t : Ticket g b, testPoly F (Shear.weight X t.1) := by
  rw [horner_row,map_sum,Fintype.sum_sigma]
  apply sum_congr rfl
  intro x _
  simp only [Nat.card_eq_fintype_card, sum_const, card_univ]
  rw [mul_comm,← nsmul_eq_mul,map_nsmul]

theorem test_shift (F : ℕ → ℝ) (k : ℕ) (p : ℝ[X]) :
    testPoly F (X^k * p) = testPoly (fun i => F (k+i)) p := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [mul_add,map_add,map_add,hp,hq]
  | monomial i a =>
    rw [← C_mul_X_pow_eq_monomial,mul_left_comm,←pow_add,test_mono,test_mono]

def slotRemoval (x : Pos g b) (i : Idx g b) :=
  (i.1.val+1) * ((x i).val + if (x i).val < b/(i.1.val+1) then 1 else 0)

private theorem test_list (x : Pos g b) (L : List (Idx g b)) (f : ℝ → ℝ) (y : ℝ) :
    testPoly (fun i => f (y-i)) ((L.map (fun i => wt X i (x i).val)).prod) =
    mixed ((L.filter (fun i => decide ((x i).val < b/(i.1.val+1)))).map (fun i => i.1.val+1))
      f (y-(L.map (slotRemoval x)).sum) := by
  induction L generalizing y with
  | nil => simpa [mixed] using test_mono (fun i => f (y-i)) 1 0
  | cons i L ih =>
    let P := (L.map (fun i => wt (X:ℝ[X]) i (x i).val)).prod
    have hs (k : ℕ) : testPoly (fun u => f (y-u)) (X^k * P) =
        mixed ((L.filter (fun i => decide ((x i).val < b/(i.1.val+1)))).map (fun i => i.1.val+1))
          f (y-k-(L.map (slotRemoval x)).sum) := by
      rw [test_shift]
      simpa [Nat.cast_add,sub_add_eq_sub_sub,P] using ih (y-k)
    simp only [List.map_cons,List.prod_cons,List.sum_cons]
    rw [wt,Cubic.wt]
    by_cases h : (x i).val < b/(i.1.val+1)
    · simp only [if_pos h,List.filter_cons,decide_eq_true h,↓reduceIte,List.map_cons]
      rw [mul_sub,mul_one,← pow_add,sub_mul,map_sub,hs,hs,mixed_step]
      unfold slotRemoval
      simp only [if_pos h,Nat.cast_add,Nat.cast_mul,Nat.cast_one]
      congr 2 <;> ring
    · simp only [if_neg h,mul_one,List.filter_cons,decide_eq_false h,Bool.false_eq_true,↓reduceIte]
      rw [hs]
      simp only [slotRemoval,if_neg h,add_zero,Nat.cast_add,sub_add_eq_sub_sub]

theorem test_cap (x : Pos g b) (f : ℝ → ℝ) (y : ℝ) :
    testPoly (fun i => f (y-i)) (Shear.weight X x) =
    mixed (steps x) f (y-removed x) := by
  let L := (List.finRange b).product (List.finRange g)
  have hn : L.Nodup := (List.nodup_finRange b).product (List.nodup_finRange g)
  have he : L.toFinset = univ := by ext ⟨i,j⟩; simp [L,List.mem_product,List.mem_finRange]
  have h := test_list x L f y
  rw [← List.prod_toFinset _ hn,←List.sum_toFinset _ hn,he] at h
  exact h

end
end A002956.Correction
