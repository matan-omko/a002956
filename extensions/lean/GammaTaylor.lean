import GammaCoeffs

/-! # Uniform Taylor bound for the truncated power in the gamma integral

On the inner interval use the real Lagrange remainder. On the outer
interval the entire truncated sum is controlled by an exponential series.
-/
open Real Finset Set
noncomputable section
namespace A002956.PositiveStencil

variable {p y : ℝ} {L k : ℕ}

theorem binCoeff_abs (hp : 0 ≤ p) (hk : k ≤ L) :
    |binCoeff p k| ≤ (p+L)^k / (k.factorial:ℝ) := by
  rw [binCoeff,abs_div,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) k.factorial),falling,Finset.abs_prod]
  apply div_le_div_of_nonneg_right _ (by positivity)
  calc
    _ ≤ ∏ _i ∈ Finset.range k, (p+(L:ℝ)) := by
      apply Finset.prod_le_prod (fun _ _ => abs_nonneg _)
      intro i hi
      have h : (i:ℝ) ≤ L := by exact_mod_cast (mem_range.mp hi).le.trans hk
      exact abs_le.mpr ⟨by linarith [Nat.cast_nonneg (α:=ℝ) i],by linarith⟩
    _ = _ := by simp

private theorem truncated_deriv (p : ℝ) (hy : 0 < y) (hy' : y ≤ 1/2)
    (k : ℕ) (t : ℝ) (ht : t ∈ Icc (0:ℝ) y) :
    iteratedDerivWithin k (fun x : ℝ => (1-x)^p) (Icc (0:ℝ) y) t =
      falling p k * (1-t)^(p-(k:ℝ)) := by
  induction k generalizing t with
  | zero => simp [falling]
  | succ k ih =>
    have ht₀ : 1-t ≠ 0 := by linarith [ht.2]
    have hf := (((hasDerivAt_id' t).const_sub 1).rpow_const
      (p:=p-(k:ℝ)) (Or.inl ht₀)).const_mul (falling p k)
    rw [iteratedDerivWithin_succ, (hf.hasDerivWithinAt.congr ih (ih _ ht)).derivWithin
      (uniqueDiffOn_Icc hy t ht)]
    rw [Nat.cast_succ,show p-((k:ℝ)+1)=p-(k:ℝ)-1 by ring]
    simp only [falling,prod_range_succ]
    ring

private theorem inner_expansion (p : ℝ) (hy : 0 < y) (hy' : y ≤ 1/2)
    (hL : 0 < L) :
    ∃ t ∈ Ioo (0:ℝ) y, (1-y)^p - ∑ k ∈ Finset.range L, binCoeff p k * y^k =
      binCoeff p L * (1-t)^(p-(L:ℝ)) * y^L := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hL.ne'
  let f (t : ℝ) := (1-t)^p
  have hf : ContDiffOn ℝ (↑(n+1:ℕ)) f (Icc (0:ℝ) y) := by
    exact ContDiffOn.rpow_const_of_ne (contDiffOn_const.sub contDiffOn_id)
      (fun t ht => by linarith [ht.2])
  have hf' := hf.differentiableOn_iteratedDerivWithin (m:=n) (by exact_mod_cast Nat.lt_succ_self n)
    (uniqueDiffOn_Icc hy)
  obtain ⟨t,ht,he⟩ := taylor_mean_remainder_lagrange (n:=n) hy (hf.of_le
    (by exact_mod_cast (Nat.le_succ n))) (hf'.mono Ioo_subset_Icc_self)
  have htaylor : taylorWithinEval f n (Icc (0:ℝ) y) 0 y =
      ∑ k ∈ Finset.range (n+1), binCoeff p k * y^k := by
    rw [taylor_within_apply]
    refine sum_congr rfl fun k _ => ?_
    rw [show f = _ from (rfl : f = fun t : ℝ => (1-t)^p),truncated_deriv p hy hy' k 0
      ⟨le_rfl,hy.le⟩,sub_zero,sub_zero,one_rpow,smul_eq_mul,binCoeff]
    ring
  rw [htaylor,sub_zero] at he
  unfold f at he
  rw [truncated_deriv p hy hy' (n+1) t (Ioo_subset_Icc_self ht)] at he
  refine ⟨t,ht,?_⟩
  rw [he,binCoeff,Nat.succ_eq_add_one]
  ring

private theorem inner_bound (hp : 0 ≤ p) (hy : 0 < y) (hy' : y ≤ 1/2)
    (hL : 0 < L) :
    |(1-y)^p - ∑ k ∈ Finset.range L, binCoeff p k * y^k| ≤
      (1+exp (p+L)) * (2*y)^L := by
  obtain ⟨t,ht,he⟩ := inner_expansion p hy hy' hL
  have h : 0 < 1-t := by linarith [ht.2]
  have hs : (1-t)^(p-(L:ℝ)) ≤ 2^L := by
    rw [rpow_sub h,rpow_natCast]
    apply (div_le_iff₀ (by positivity)).mpr
    rw [← mul_pow]
    exact (rpow_le_one h.le (by linarith [ht.1]) hp).trans
      (one_le_pow₀ (by linarith [ht.2]))
  have hc := (binCoeff_abs hp (le_refl L)).trans (pow_div_factorial_le_exp _ (by positivity) L)
  rw [he,abs_mul,abs_mul,abs_of_nonneg (pow_nonneg hy.le L),
    abs_of_nonneg (Real.rpow_nonneg h.le _),mul_pow,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (mul_le_mul (by linarith : |binCoeff p L| ≤ 1 + exp (p+L))
    hs (by positivity) (by positivity)) (by positivity)

theorem gamma_taylor (hp : 0 ≤ p) (hy : 0 < y) (hL : 0 < L) :
    |(if y < 1 then (1-y)^p else 0) - ∑ k ∈ Finset.range L, binCoeff p k * y^k| ≤
      (1+exp (p+L)) * (2*y)^L := by
  rcases le_or_gt y (1/2) with hy' | hy'
  · rw [if_pos (by linarith : y < 1)]
    exact inner_bound hp hy hy' hL
  have hy₂ : 1 ≤ 2*y := by linarith
  have hf : |(if y < 1 then (1-y)^p else 0)| ≤ 1 := by
    split_ifs with h
    · rw [abs_of_nonneg (rpow_nonneg (by linarith : 0 ≤ 1-y) p)]
      exact rpow_le_one (by linarith) (by linarith) hp
    · norm_num
  rw [add_mul,one_mul]
  apply (abs_sub _ _).trans
  apply add_le_add (hf.trans (one_le_pow₀ hy₂))
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply le_trans _ (mul_le_mul_of_nonneg_right (Real.sum_le_exp_of_nonneg
    (show 0 ≤ p+L by positivity) L) (by positivity : 0 ≤ (2*y)^L))
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun k hk => ?_
  have hk' := (Finset.mem_range.mp hk).le
  rw [abs_mul,abs_of_nonneg (pow_nonneg hy.le k)]
  exact mul_le_mul (binCoeff_abs hp hk')
    ((pow_le_pow_left₀ hy.le (by linarith : y ≤ 2*y) k).trans
      (pow_le_pow_right₀ hy₂ hk')) (by positivity) (by positivity)

end A002956.PositiveStencil
