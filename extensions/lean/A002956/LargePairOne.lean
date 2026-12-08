import A002956.Coefficient

namespace A002956.Euler
open Filter Finset Real LiftedParts Descent Elementary
noncomputable section

theorem one_global (tr : Truncation) :
    ∃ U : ℝ, 0<U ∧ ∀ m : ℕ, (partitions 1 m:ℝ)*((m:ℝ)+1) ≤ U*Z m := by
  obtain ⟨_,U,_,hu,h⟩ := ordinary tr
  obtain ⟨N,hN⟩ := eventually_atTop.mp h
  refine ⟨U+N+1,by positivity,?_⟩
  intro m
  have hm : (partitions 1 m:ℝ) ≤ Z m := by simpa using coefficient_simple (by decide : 0<1) m
  have hz := zpos m
  by_cases hmn : N≤m
  · have he := (hN m hmn).2
    unfold partitionPart at he
    linarith [mul_nonneg (Nat.cast_nonneg N) hz.le]
  · have le : (m:ℝ)≤N := by exact_mod_cast (le_of_not_ge hmn)
    rw [mul_comm _ (Z m)]
    exact mul_le_mul hm (by linarith) (by positivity) hz.le

def margin : ℝ := min ((c/4)^2) ((c/4)^4/2)

theorem margin_pos : 0<margin := by
  have hc := c_pos
  unfold margin
  positivity

def gap (u : ℝ) (m : ℕ) := (c/2 - u*√m)^2/u

theorem gap_identity {u : ℝ} (hu : 0<u) (m : ℕ) :
    gap u m + c*√m + (m:ℝ)*(-u) = π^2/6/u := by
  have h : π^2/6=(c/2)^2 := by
    unfold c
    rw [div_pow,div_pow,mul_pow,Real.sq_sqrt (by norm_num)]
    ring
  rw [h,gap]
  field_simp
  linear_combination 4 * u^2 * Real.sq_sqrt (Nat.cast_nonneg m)

theorem gap_margin {u : ℝ} (hu : 0<u) (m : ℕ) :
    margin ≤ ((m:ℝ)+1)*u^2*exp (gap u m) := by
  have hc := c_pos
  have hn : 0≤gap u m := by unfold gap; positivity
  by_cases large : c/4 ≤ u*√m
  · refine (min_le_left _ _).trans ?_
    have he := pow_le_pow_left₀ (by positivity) large 2
    rw [mul_pow,Real.sq_sqrt (Nat.cast_nonneg m)] at he
    apply he.trans
    apply le_trans _ (le_mul_of_one_le_right (by positivity : 0≤((m:ℝ)+1)*u^2)
      (one_le_exp_iff.mpr hn))
    nlinarith [sq_nonneg u]
  · refine (min_le_right _ _).trans ?_
    have ht : c/4 ≤ c/2 - u*√m := by linarith
    have he := pow_le_pow_left₀ (by positivity) ht 4
    have hs := Real.sum_le_exp_of_nonneg hn 3
    norm_num [sum_range_succ,Nat.factorial] at hs
    have hu2 : gap u m ^ 2 /2 ≤ exp (gap u m) := by linarith
    calc
      _ ≤ (c/2 - u*√m)^4/2 := by gcongr
      _ = u^2 * (gap u m ^ 2/2) := by unfold gap; field_simp; ring
      _ ≤ u^2 * exp (gap u m) := mul_le_mul_of_nonneg_left hu2 (sq_nonneg _)
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_right _ (exp_pos _).le
        exact le_mul_of_one_le_left (by positivity) (by simp)

/-- Pointwise tilted coefficient estimate for the first color.
The constant is independent of the mass and tilt. -/
theorem one_color (tr : Truncation) :
    ∃ C : ℝ, 0<C ∧ ∀ u : ℝ, 0<u → ∀ m : ℕ,
      (partitions 1 m:ℝ)*exp (-u)^m ≤ C*u^2*exp (Real.pi^2/6/u) := by
  obtain ⟨U,hU,h⟩ := one_global tr
  have hd := margin_pos
  refine ⟨U/margin,by positivity,?_⟩
  intro u hu m
  have hgap := gap_margin hu m
  have hm := h m
  unfold Z at hm
  rw [← gap_identity hu m,exp_add,exp_add,exp_nat_mul]
  apply le_of_mul_le_mul_right _ hd
  calc
    _ ≤ (partitions 1 m:ℝ)*exp (-u)^m * (((m:ℝ)+1)*u^2*exp (gap u m)) :=
      mul_le_mul_of_nonneg_left hgap (by positivity)
    _ = ((partitions 1 m:ℝ)*((m:ℝ)+1)) * (exp (-u)^m*u^2*exp (gap u m)) := by ring
    _ ≤ (U * exp (c*√m)) * (exp (-u)^m*u^2*exp (gap u m)) :=
      mul_le_mul_of_nonneg_right hm (by positivity)
    _ = _ := by field_simp; ring

end
end A002956.Euler
