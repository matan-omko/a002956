import SharpType

/-! # Taking the worst case over the integers

At a prescribed order the power and secondary terms may have different signs.
The lower hypothesis only needs to control their difference.
-/

open Real Filter
open scoped Topology
noncomputable section
namespace A002956.PolarEnvelope

private theorem absorb {c d : ℝ} (hc : 0 < c) (hd : c < d) :
    ∀ᶠ m : ℕ in atTop, c^m+c^m < d^m := by
  have he : 1 < d/c := (one_lt_div hc).mpr hd
  filter_upwards [(tendsto_pow_atTop_atTop_of_one_lt he).eventually (eventually_gt_atTop 2)]
    with m hm
  rw [div_pow,lt_div_iff₀ (pow_pos hc _),two_mul] at hm
  exact hm

variable {X V B D : ℕ → ℝ} {A C : ℝ} {f : ℕ → ℕ → ℝ}

private theorem whole_upper (ha : 0 < A) (hc : 0 ≤ C) (hx : ∀ n, 0 ≤ X n)
    (hv : Tendsto V atTop atTop)
    (hs : ∀ᶠ n in atTop, 2 * log (V n) * X n ^ 2 = V n ^ 2)
    (hb : Tendsto B atTop (𝓝 A))
    (upper : ∀ᶠ m in atTop, ∀ n, f m n ≤
      (C * √(m:ℝ))^m + X n ^ m * exp (-(B n * V n)))
    {a : ℝ} (ha' : √(typeSq A) < a) :
    ∀ᶠ m in atTop, BddAbove (Set.range (f m)) ∧ scale m ^ m * maxError f m ≤ a^m := by
  obtain ⟨u,hu,hua⟩ := exists_between ha'
  have hu0 := lt_of_le_of_lt (sqrt_nonneg _) hu
  filter_upwards [upper,uniform_pole ha hv hs hb hu,
      (scale_small C).eventually_lt_const hu0,absorb hu0 hua,eventually_gt_atTop 1]
    with m hm hq hp hh hm1
  have hm0 : 0 < m := by omega
  have hw : 0 < scale m ^ m := pow_pos (scale_pos hm1) _
  have hbound : ∀ n, f m n ≤ a^m/scale m^m := by
    intro n
    rw [le_div_iff₀ hw, mul_comm]
    apply (mul_le_mul_of_nonneg_left (hm n) hw.le).trans
    rw [← pole_pow hm0,mul_add,← mul_pow,← mul_pow]
    apply le_trans _ hh.le
    exact add_le_add (pow_le_pow_left₀ (mul_nonneg (scale_nonneg _) (by positivity)) hp.le m)
      (pow_le_pow_left₀ (mul_nonneg (scale_nonneg _)
        (mul_nonneg (hx n) (exp_pos _).le)) (hq n).le m)
  have hbnd : a ^ m / scale m ^ m ∈ upperBounds (Set.range (f m)) := by
    rintro y ⟨n, rfl⟩
    exact hbound n
  refine ⟨⟨_,hbnd⟩,?_⟩
  rw [mul_comm,← le_div_iff₀ hw]
  exact csSup_le (Set.range_nonempty _) hbnd

/-- The analytic estimates give both existence of a finite supremum at all
sufficiently large orders and the sharp asymptotic type. Here X(n) = n^(1/4)
and B(n), D(m) are the upper and lower exponential rates. The witness input
i(m) only needs the balanced scaling V(i(m))/m → 1/A. -/
theorem uniform_type (ha : 0 < A) (hc : 0 ≤ C) (hx : ∀ n, 0 ≤ X n)
    (hv : Tendsto V atTop atTop)
    (hs : ∀ᶠ n in atTop, 2 * log (V n) * X n ^ 2 = V n ^ 2)
    (hb : Tendsto B atTop (𝓝 A)) (hd : Tendsto D atTop (𝓝 A))
    {i : ℕ → ℕ} (hi : Tendsto i atTop atTop)
    (hr : Tendsto (fun m => V (i m) / (m:ℝ)) atTop (𝓝 (1/A)))
    (hf : ∀ m n, 0 ≤ f m n)
    (upper : ∀ᶠ m in atTop, ∀ n, f m n ≤
      (C * √(m:ℝ))^m + X n ^ m * exp (-(B n * V n)))
    (lower : ∀ᶠ m in atTop, X (i m)^m * exp (-(D m * V (i m))) ≤
      f m (i m) + (C * √(m:ℝ))^m) :
    (∀ᶠ m in atTop, BddAbove (Set.range (f m))) ∧
    Tendsto (fun m => scale m * (maxError f m) ^ ((m:ℝ)⁻¹)) atTop (𝓝 (√(typeSq A))) := by
  have ht : 0 < √(typeSq A) := by unfold typeSq; positivity
  have hbd := (whole_upper ha hc hx hv hs hb upper (lt_add_one (√(typeSq A)))).mono
    fun _ h => h.1
  have hn : ∀ᶠ m in atTop, 0 ≤ maxError f m := by
    filter_upwards [hbd] with m hm
    exact (hf m 1).trans (le_csSup hm (Set.mem_range_self 1))
  refine ⟨hbd,tendsto_order.mpr ⟨?_,?_⟩⟩
  · intro a h
    obtain ⟨u,hu,ht'⟩ := exists_between (max_lt h ht)
    obtain ⟨v,hv',hv''⟩ := exists_between ht'
    have hq := attained_pole (X := X ∘ i) (V := V ∘ i) ha (hv.comp hi)
      (Eventually.of_forall fun n => hx _) (hi.eventually hs) hd hr
    have hu0 := (max_lt_iff.mp hu).2
    filter_upwards [lower,hn,hbd,hq.eventually_const_lt hv'',
      (scale_small C).eventually_lt_const hu0, absorb hu0 hv',eventually_gt_atTop 1]
      with m hm hmn hmb hmq hmp hma hm1
    have hm0 : 0 < m := by omega
    have hsm := scale_nonneg m
    have hm' := mul_le_mul_of_nonneg_left hm (pow_nonneg hsm m)
    rw [← pole_pow hm0, mul_add,← mul_pow,← mul_pow] at hm'
    have hp := pow_le_pow_left₀ (mul_nonneg hsm (by positivity : 0 ≤ C * √(m:ℝ))) hmp.le m
    have hq' := pow_le_pow_left₀ (hu0.le.trans hv'.le) hmq.le m
    have hr' := mul_le_mul_of_nonneg_left (le_csSup hmb (Set.mem_range_self (i m)))
      (pow_nonneg hsm m)
    have hlt : u^m < scale m ^ m * maxError f m := by
      refine lt_of_add_lt_add_right (a:=u^m) ?_
      exact hma.trans_le (hq'.trans (hm'.trans (add_le_add hr' hp)))
    refine (max_lt_iff.mp hu).1.trans (lt_of_pow_lt_pow_left₀ m (mul_nonneg hsm
      (Real.rpow_nonneg hmn _)) ?_)
    rw [mul_pow, Real.rpow_inv_natCast_pow hmn hm0.ne']
    exact hlt
  · intro a h
    obtain ⟨u,hu,hua⟩ := exists_between h
    filter_upwards [whole_upper ha hc hx hv hs hb upper hu,hn,eventually_gt_atTop 0]
      with m hm hmn hm0
    refine lt_of_le_of_lt (le_of_pow_le_pow_left₀ hm0.ne' (ht.trans hu).le ?_) hua
    rw [mul_pow,Real.rpow_inv_natCast_pow hmn hm0.ne']
    exact hm.2

end A002956.PolarEnvelope
