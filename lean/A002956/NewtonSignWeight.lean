import A002956.NewtonSignDefs

namespace A002956.Cubic
open Finset
noncomputable section
variable {R : Type*} [CommRing R] {b : ℕ} (z : R)

theorem wt_sum (i : Fin b) : (∑ k : Fin (b/(i.val+1)+1), wt z i k.val) = 1 := by
  rw [Fin.sum_univ_castSucc]
  simp only [wt,Fin.coe_castSucc,Fin.isLt,↓reduceIte,Fin.val_last,lt_self_iff_false,mul_one]
  let f (k : ℕ) := z^((i.val+1)*k)
  have h (k : ℕ) : z^((i.val+1)*k)*(1-z^(i.val+1))=f k-f (k+1) := by
    simp [f,Nat.mul_succ,pow_add,mul_sub]
  simp_rw [h]
  rw [Fin.sum_univ_eq_sum_range (fun k => f k - f (k+1)),sum_range_sub']
  simp [f]

theorem all_wt (b : ℕ) : (∑ x : Pos b, ∏ i, wt z i (x i).val) = 1 := by
  rw [← Fintype.prod_sum (fun i : Fin b => fun k : Fin (b/(i.val+1)+1) => wt z i k.val)]
  simp [wt_sum]

private abbrev Cap (i : Fin b) := Fin (b/(i.val+1)+1)

private def swapAt (i : Fin b) : (Cap i × Pos b) ≃ (Cap i × Pos b) :=
  Equiv.mk (fun p => (p.2 i, Function.update p.2 i p.1))
    (fun p => (p.2 i, Function.update p.2 i p.1))
    (fun p => by simp) (fun p => by simp)

/-- Resampling one coordinate of a product of geometric weights. -/
theorem wt_update (i : Fin b) (f : Pos b → R) :
    (∑ k : Fin (b/(i.val+1)+1), wt z i k.val *
      ∑ x : Pos b, (∏ j, wt z j (x j).val) * f (Function.update x i k)) =
    ∑ x : Pos b, (∏ j, wt z j (x j).val) * f x := by
  conv_rhs => rw [← one_mul (∑ x : Pos b, _),← wt_sum z i,sum_mul]
  simp only [mul_sum]
  let F (p : Cap i × Pos b) := wt z i p.1.val *
    ((∏ j, wt z j (p.2 j).val) * f (Function.update p.2 i p.1))
  let G (p : Cap i × Pos b) := wt z i p.1.val *
    ((∏ j, wt z j (p.2 j).val) * f p.2)
  rw [← Fintype.sum_prod_type F,← Fintype.sum_prod_type G]
  refine Fintype.sum_equiv (swapAt i) _ _ ?_
  rintro ⟨k,x⟩
  change wt z i k.val * ((∏ j, wt z j (x j).val) * f (Function.update x i k)) =
    wt z i (x i).val * ((∏ j, wt z j (Function.update x i k j).val) * f (Function.update x i k))
  rw [← mul_prod_erase _ _ (mem_univ i),← mul_prod_erase _ (fun j =>
    wt z j (Function.update x i k j).val) (mem_univ i), Function.update_self]
  have he : (∏ j ∈ univ.erase i, wt z j (Function.update x i k j).val) =
      ∏ j ∈ univ.erase i, wt z j (x j).val := by
    refine prod_congr rfl fun j hj => ?_
    rw [Function.update_of_ne (mem_erase.mp hj).1]
  rw [he]
  ring

end
end A002956.Cubic
