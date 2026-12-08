import A002956.CoefficientHeight

/-! # Exponential cost of the capped multiplicities

The product of the size-dependent caps is bounded by one binomial coefficient.
Use k = 1 for the negative ledger, k = 2 for the signed positive transfer. -/
namespace A002956.Deep
open Finset Transfer DeepProfile ProfileRow
noncomputable section

theorem cap_product {g b L : ℕ} (hbg : b*g ≤ L) (k : ℕ) :
    (k^k)^L * (∏ i : Fin b, (1+k*(b/(i.val+1))))^g ≤ ((k+1)^(k+1))^L := by
  rw [Fin.prod_univ_eq_prod_range (fun i => 1+k*(b/(i+1)))]
  have h : ∏ i ∈ range b, (1+k*(b/(i+1))) ≤ (k*b+b).choose b := by
    apply Nat.le_of_mul_le_mul_right _ (Nat.factorial_pos b)
    have he : (k*b+b).choose b * b.factorial = (k*b+1).ascFactorial b := by
      apply Nat.eq_of_mul_eq_mul_left (Nat.factorial_pos (k*b))
      rw [← mul_assoc,mul_comm (k*b).factorial,Nat.add_choose_mul_factorial_mul_factorial,
        Nat.factorial_mul_ascFactorial]
    rw [he,← prod_range_add_one_eq_factorial,← prod_mul_distrib,Nat.ascFactorial_eq_prod_range]
    refine prod_le_prod' fun i _ => ?_
    rw [add_mul,one_mul,mul_assoc]
    have := Nat.mul_le_mul_left k (Nat.div_mul_le_self b (i+1))
    omega
  have hu : (k^k)^b * (k*b+b).choose b ≤ ((k+1)^(k+1))^b := by
    rw [←pow_mul,←pow_mul,add_mul,one_mul,add_comm k 1,add_pow]
    have he := single_le_sum (s:=range (k*b+b+1))
      (f:=fun i => 1^i*k^(k*b+b-i)*(k*b+b).choose i) (fun _ _ => Nat.zero_le _)
      (mem_range.mpr (show b < k*b+b+1 by omega))
    simpa only [one_pow,one_mul,Nat.add_sub_cancel] using he
  have hv := Nat.pow_le_pow_left ((Nat.mul_le_mul_left ((k^k)^b) h).trans hu) g
  rw [mul_pow,← pow_mul (k^k),← pow_mul ((k+1)^(k+1))] at hv
  have hk : k^k ≤ (k+1)^(k+1) :=
    (Nat.pow_le_pow_left (Nat.le_succ k) k).trans (Nat.pow_le_pow_right (by omega) (by omega))
  calc
    _ = (k^k)^(L-b*g) * ((k^k)^(b*g) * (∏ i ∈ range b, (1+k*(b/(i+1))))^g) := by
      rw [←mul_assoc,←pow_add,Nat.sub_add_cancel hbg]
    _ ≤ ((k+1)^(k+1))^(L-b*g) * ((k+1)^(k+1))^(b*g) :=
      Nat.mul_le_mul (Nat.pow_le_pow_left hk _) hv
    _ = _ := by rw [←pow_add,Nat.sub_add_cancel hbg]

theorem height_caps {g b L : ℕ} (hbg : b*g ≤ L) :
    (((List.finRange b).product (List.finRange g)).map
      (fun i => (1:ℝ)+2*(↑(b/(i.1.val+1):ℕ):ℝ))).prod ≤ (27/4)^L := by
  have he : ((List.finRange b).product (List.finRange g)).toFinset = univ := by
    ext ⟨i,j⟩
    simp [List.mem_product,List.mem_finRange]
  rw [←List.prod_toFinset (l:=(List.finRange b).product (List.finRange g)) _ ((List.nodup_finRange b).product (List.nodup_finRange g)),he,
    Fintype.prod_prod_type]
  simp only [prod_const,card_univ,Fintype.card_fin,prod_pow]
  rw [div_pow,le_div_iff₀ (by positivity),mul_comm]
  have h : 4^L * (∏ i : Fin b, (1+2*(b/(i.val+1))))^g ≤ 27^L := cap_product hbg 2
  exact_mod_cast h

end
end A002956.Deep
