import A002956.QuantNewtonTail

namespace A002956.Low
open A002956.Explicit Real DeepProfile DeepNewton LiftedParts Differences Finset
noncomputable section

variable {g b q d k : ℕ}

private theorem top_le (hk : k ≤ 5) (hq : 2000 ≤ q) :
    q ≤ top k 1000 q ∧ (top k 1000 q:ℝ) ≤ q + 2000*√q := by
  obtain ⟨hl,hu⟩ := top_window k 1000 q (by omega)
  have he : (k:ℝ) ≤ 5 := by exact_mod_cast hk
  refine ⟨hl,hu.trans (add_le_add_left ?_ _)⟩
  apply mul_le_mul_of_nonneg_right _ (sqrt_nonneg _)
  push_cast
  nlinarith [Nat.cast_nonneg (α:=ℝ) k]

private theorem delta_le (hg : 0 < g) (hk : k ≤ 5) (hq : 2000 ≤ q)
    {U : ℝ} (hwin : ∀ m : ℕ, q ≤ m → (m:ℝ) ≤ q + 2000*√q → partitionPart g m ≤ U)
    (s : ℤ) (h1 : -1000 ≤ s) (h2 : s ≤ 1000) :
    |delta (partitionPart g) k ((q:ℤ)+s).toNat| ≤ 2^k * U / (q:ℝ)^((k:ℝ)/2) := by
  have hq' : 0 < (q:ℝ) := by exact_mod_cast (show 0<q by omega)
  obtain ⟨hl,hu⟩ := top_le hk hq
  have hf := Differences.finite_bound (k:=k) (s:=((q:ℤ)+s).toNat)
    (M:=Nat.sqrt q) (N:=top k 1000 q) hg (by omega) (by unfold top; omega)
  rw [le_div_iff₀ (by positivity)]
  exact ((mul_le_mul_of_nonneg_left (sqrt_factor q k) (abs_nonneg _)).trans hf).trans
    (mul_le_mul_of_nonneg_left (hwin _ hl hu) (by positivity))

set_option exponentiation.threshold 1100 in
set_option maxRecDepth 4096 in
private theorem total (hk : k ≤ 5) (t : Poly.Terms)
    (ht : Poly.short t) (hm : Poly.mass t ≤ 15^63 * 17^72) :
    (Poly.mass (tail t k):ℝ) * 2^k ≤ exp 10000 := by
  have hlt : Poly.mass (tail t k) * 2^k ≤ 2^1000 := by
    calc
      _ ≤ 1000^5 * (15^63 * 17^72) * 2^5 :=
        Nat.mul_le_mul ((Poly.tail_le t ht k).2.trans (Nat.mul_le_mul
          (Nat.pow_le_pow_right (by decide) hk) hm)) (Nat.pow_le_pow_right (by decide) hk)
      _ ≤ _ := by decide
  have h2 : (2:ℝ) ≤ exp 1 := by linarith [add_one_le_exp (1:ℝ)]
  calc
    _ ≤ (2:ℝ)^1000 := by exact_mod_cast hlt
    _ ≤ (exp 1)^1000 := pow_le_pow_left₀ (by norm_num) h2 _
    _ ≤ _ := by rw [← exp_nat_mul,exp_le_exp]; norm_num

/-- The exact Newton expansion for each of the nine rows, with a bound
uniform over every stencil and every input in the given window. -/
theorem newton_bound (hg : 0 < g) (hg9 : g ≤ 9) (hb : b ≤ 7) (hd : d ≤ 4)
    (hq : 2000 ≤ q) {U : ℝ} (hU : 0 ≤ U)
    (hwin : ∀ m : ℕ, q ≤ m → (m:ℝ) ≤ q + 2000*√q → partitionPart g m ≤ U) :
    |DeepNewton.apply (stencil g b) (partitionPart g) q -
      ∑ i ∈ range (d+1), (DeepNewton.coeff (stencil g b) i:ℝ)*delta (partitionPart g) i q|
      ≤ exp 10000 * U / (q:ℝ)^(((d:ℝ)+1)/2) := by
  obtain ⟨hs,hm⟩ := Poly.stencil_le hg9 hb
  have hf : fits (stencil g b) q := by
    intro p hp
    have := hs p hp
    omega
  have hk : d+1 ≤ 5 := by omega
  rw [DeepNewton.exact_at _ (d+1) q hf,add_sub_cancel_left]
  apply (Poly.apply_le (delta_le hg hk hq hwin) _ (Poly.tail_le _ hs _).1).trans
  rw [← mul_div_assoc,← mul_assoc,Nat.cast_succ]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (total hk _ hs hm) hU)
    (by positivity)

end
end A002956.Low
