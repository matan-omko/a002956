import A002956.LowRowsWeight

namespace A002956.Low
open Real Descent Finset
noncomputable section

private theorem stencil_bound {g j : ℕ} (hg : g≤9) (hj : j≤4) :
    |(((moments g)[j]?.getD 0 : ℚ) : ℝ)| ≤ 500 := by
  interval_cases g <;> interval_cases j <;> norm_num [moments, List.getElem?_cons, abs_le]

private theorem delta_bound {f u : ℕ → ℝ} {q : ℕ} {D : ℝ}
    (base : ∀ m : ℕ, q≤m → m≤q+4 → |f m - u m| ≤ D)
    (j m : ℕ) (hm : q≤m) (hmj : m+j≤q+4) :
    |delta f j m - delta u j m| ≤ 2^j*D := by
  induction j generalizing m with
  | zero => simpa [delta] using base m hm (by omega)
  | succ j ih =>
    rw [delta,delta,sub_sub_sub_comm]
    apply (abs_sub _ _).trans
    rw [pow_succ]
    linarith only [ih (m+1) (by omega) (by omega),ih m hm (by omega)]

private theorem stencil_error {n g q : ℕ} (hi : g≤9)
    (he : ∀ m : ℕ, q≤m → m≤q+4 → |partitionPart g m - elementaryPart g m| ≤
      exp 100000 * Z n / (q:ℝ)^(13/4:ℝ)) :
    |(∑ j ∈ range (degree g+1),
       (((moments g)[j]?.getD 0 : ℚ) : ℝ) * delta (partitionPart g) j q) -
     (∑ j ∈ range (degree g+1),
       (((moments g)[j]?.getD 0 : ℚ) : ℝ) * delta (elementaryPart g) j q)| ≤
    exp 110000 * Z n / (q:ℝ)^(13/4:ℝ) := by
  let D := exp 100000 * Z n / (q:ℝ)^(13/4:ℝ)
  have hz := zpos n
  have hd : 0 ≤ D := by unfold D; positivity
  have hg : degree g ≤ 4 := by unfold degree; omega
  rw [← sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  apply le_trans (b:=∑ _j ∈ range (degree g+1), 500*(16*D))
  · apply sum_le_sum
    intro j hj
    have hj' : j≤4 := by have := mem_range.mp hj; omega
    have ha := delta_bound he j q le_rfl (by omega)
    have hb : (2:ℝ)^j ≤ 16 := (pow_le_pow_right₀ (by norm_num : (1:ℝ)≤2) hj').trans
      (by norm_num)
    rw [←mul_sub,abs_mul]
    exact mul_le_mul (stencil_bound hi hj') (ha.trans (mul_le_mul_of_nonneg_right hb hd))
      (abs_nonneg _) (by norm_num)
  rw [sum_const,nsmul_eq_mul,card_range]
  have hc : (↑(degree g + 1:ℕ):ℝ) ≤ 5 := by exact_mod_cast (show degree g + 1 ≤ 5 by omega)
  have hh : 40000 * exp 100000 ≤ exp 110000 := by
    rw [← le_div_iff₀ (exp_pos _),← exp_sub]
    have he2 : (2:ℝ) ≤ exp 1 := by linarith [add_one_le_exp 1]
    apply le_trans (by norm_num : (40000:ℝ) ≤ 2^16)
    apply le_trans (pow_le_pow_left₀ (by norm_num) he2 16)
    rw [← exp_nat_mul,exp_le_exp]; norm_num
  calc
    _ ≤ 5*(500*(16*D)) := mul_le_mul_of_nonneg_right hc (by positivity)
    _ = (40000 * exp 100000) * Z n / (q:ℝ)^(13/4:ℝ) := by unfold D; ring
    _ ≤ _ := by gcongr

theorem quant_compare {n : ℕ} (h : (800:ℝ) ≤ log (n:ℝ)) (lo : Explicit.Lower n)
    (he : ∀ g q m : ℕ, n=g*q → 0<g → g≤9 → q≤m → m≤q+4 →
      |partitionPart g m - elementaryPart g m| ≤ exp 100000 * Z n / (q:ℝ)^(13/4:ℝ)) :
    |E n - F n| ≤ exp 110100 * remainderScale n / 10 := by
  let D := exp 110100 * remainderScale n
  have hd : 0 ≤ D := by unfold D remainderScale scale rate; positivity
  unfold E F total
  rw [← sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  apply le_trans (b:=∑ _g ∈ rows, D/1000)
  · apply sum_le_sum
    intro g hg
    obtain ⟨gp,gi⟩ := mem_Icc.mp hg
    by_cases hgn : g ∣ n
    · obtain ⟨q,eq⟩ := hgn
      have hh := stencil_error (n:=n) (q:=q) gi (fun m => he g q m eq gp gi)
      rw [formulaRow,formulaRow,if_pos (show g∣n from ⟨q,eq⟩),
        if_pos (show g∣n from ⟨q,eq⟩),← mul_sub,abs_mul,abs_of_nonneg (Nat.cast_nonneg _)]
      rw [show n/g = q by rw [eq,Nat.mul_div_cancel_left _ gp]]
      exact (mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg q.totient)).trans
        (weight_rows h lo eq gp gi)
    · simp only [formulaRow,if_neg hgn,sub_self,abs_zero]
      positivity
  rw [sum_const,nsmul_eq_mul,show rows.card=9 by decide]
  change (↑(9:ℕ):ℝ) * (D/1000) ≤ D/10
  push_cast
  linarith

end
end A002956.Low
