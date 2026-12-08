import BalancedRate

/-! A Gevrey bound up to any positive fraction of the square root
extends to all orders and inputs once the coefficients are controlled. -/
open Real Finset
noncomputable section
namespace A002956.PolarEnvelope

private theorem factorial_sqrt {k m : ℕ} (h : k ≤ m) :
    √(k.factorial:ℝ) ≤ (√(m:ℝ))^k := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [sq_sqrt (by positivity), pow_right_comm, sq_sqrt (by positivity)]
  exact_mod_cast (Nat.factorial_le_pow k).trans (Nat.pow_le_pow_left h k)

private theorem absorb_size {m : ℕ} (hm : 0 < m) :
    (m:ℝ) + 2 ≤ (4:ℝ)^m := by
  have hh : ((m+1:ℕ):ℝ) ≤ 2^m := by exact_mod_cast (Nat.lt_two_pow_self (n:=m))
  push_cast at hh
  calc
    (m:ℝ) + 2 ≤ 2 * 2^m := by linarith
    _ ≤ 2^m * 2^m := mul_le_mul_of_nonneg_right
      (le_self_pow₀ (by norm_num) hm.ne') (by positivity)
    _ = (4:ℝ)^m := by rw [← mul_pow, show (2:ℝ)*2 = 4 by norm_num]

private theorem outside_window {f S : ℕ → ℝ} {C : ℕ → ℕ → ℝ} {H D L : ℝ}
    {m n : ℕ} (hm : 0 < m)
    (hH : 1 ≤ H) (hD : 0 ≤ D) (hL : D ≤ L)
    (hf : |f n| ≤ H) (hs : |S n| ≤ H) (hz : |C 0 n| ≤ H)
    (hC : ∀ k : ℕ, 0 < k → ∀ n : ℕ, |C k n| ≤ D^k * √(k.factorial:ℝ))
    (hu : 1 ≤ L * √((m:ℝ) / √(n:ℝ))) :
    |f n - (∑ k ∈ range m, C k n * (X n)⁻¹ ^ k) - S n| ≤
      (4 * H * L * √((m:ℝ) / √(n:ℝ)))^m := by
  let z := √((m:ℝ) / √(n:ℝ))
  have hz0 : 0 ≤ z := by unfold z; positivity
  have he : √(m:ℝ) * (X n)⁻¹ = z := by
    rw [X, ← div_eq_mul_inv, show z = _ from sqrt_div (by positivity : 0 ≤ (m:ℝ)) _]
  have hp : 1 ≤ (L*z)^m := one_le_pow₀ hu
  have hH0 := zero_le_one.trans hH
  have hJ : H ≤ H * (L*z)^m := le_mul_of_one_le_right hH0 hp
  have hsum : |∑ k ∈ range m, C k n * (X n)⁻¹ ^ k| ≤ (m:ℝ) * (H * (L*z)^m) := by
    apply (abs_sum_le_sum_abs _ _).trans
    have hb (k : ℕ) (hk : k ∈ range m) : |C k n * (X n)⁻¹ ^ k| ≤ H * (L*z)^m := by
      by_cases hk0 : k = 0
      · simpa [hk0] using hz.trans hJ
      have hkm := (mem_range.mp hk).le
      have hx : 0 ≤ (X n)⁻¹ := by unfold X; positivity
      rw [abs_mul, abs_pow, abs_of_nonneg hx]
      calc
        _ ≤ (D^k * (√(m:ℝ))^k) * (X n)⁻¹ ^ k := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          exact (hC k (Nat.pos_of_ne_zero hk0) n).trans
            (mul_le_mul_of_nonneg_left (factorial_sqrt hkm) (by positivity))
        _ = (D*z)^k := by rw [mul_assoc, ← mul_pow, he, ← mul_pow]
        _ ≤ (L*z)^k := pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right hL hz0) _
        _ ≤ (L*z)^m := pow_le_pow_right₀ hu hkm
        _ ≤ H*(L*z)^m := le_mul_of_one_le_left (zero_le_one.trans hp) hH
    simpa only [sum_const, card_range, nsmul_eq_mul] using sum_le_sum hb
  calc
    _ ≤ (H * (L*z)^m + (m:ℝ) * (H * (L*z)^m)) + H * (L*z)^m :=
      (abs_sub _ _).trans (add_le_add
        ((abs_sub _ _).trans (add_le_add (hf.trans hJ) hsum)) (hs.trans hJ))
    _ = ((m:ℝ)+2) * H * (L*z)^m := by ring
    _ ≤ 4^m * H^m * (L*z)^m := mul_le_mul_of_nonneg_right
      (mul_le_mul (absorb_size hm) (le_self_pow₀ hH hm.ne') hH0 (by positivity))
      (zero_le_one.trans hp)
    _ = _ := by rw [← mul_pow, ← mul_pow, ← mul_assoc]

/-- The all-order extension includes every positive input, with finite
exceptional inputs absorbed by the same enlargement of the constant. -/
theorem uniform_from_window {f S : ℕ → ℝ} {C : ℕ → ℕ → ℝ} {H B D c : ℝ} {N : ℕ}
    (hH : 1 ≤ H) (hB : 0 ≤ B) (hD : 0 ≤ D) (hc : 0 < c)
    (hf : ∀ n : ℕ, 0 < n → |f n| ≤ H) (hs : ∀ n : ℕ, 0 < n → |S n| ≤ H)
    (hz : ∀ n : ℕ, 0 < n → |C 0 n| ≤ H)
    (hC : ∀ k : ℕ, 0 < k → ∀ n : ℕ, |C k n| ≤ D^k * √(k.factorial:ℝ))
    (hw : ∀ m n : ℕ, 0 < m → 0 < n → N ≤ n → (m:ℝ) ≤ c * √(n:ℝ) →
      |f n - (∑ k ∈ range m, C k n * (X n)⁻¹ ^ k) - S n| ≤
        (B * √((m:ℝ) / √(n:ℝ)))^m) :
    ∃ B' : ℝ, 0 < B' ∧ ∀ m n : ℕ, 0 < m → 0 < n →
      |f n - (∑ k ∈ range m, C k n * (X n)⁻¹ ^ k) - S n| ≤
        (B' * √((m:ℝ) / √(n:ℝ)))^m := by
  let δ := min c (1 / √((N:ℝ)+1))
  have hd : 0 < δ := by unfold δ; positivity
  let L := D + (√δ)⁻¹
  have hL : 0 < L := by unfold L; positivity
  have hH0 := zero_lt_one.trans_le hH
  refine ⟨max B (4 * H * L), lt_of_lt_of_le (by positivity) (le_max_right _ _), ?_⟩
  intro m n hm hn
  by_cases hm' : N ≤ n ∧ (m:ℝ) ≤ c * √(n:ℝ)
  · exact (hw m n hm hn hm'.1 hm'.2).trans (pow_le_pow_left₀ (by positivity)
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)) _)
  have hd' : δ ≤ (m:ℝ) / √(n:ℝ) := by
    by_cases hN : N ≤ n
    · have ht := lt_of_not_ge (fun h => hm' ⟨hN,h⟩)
      exact (min_le_left _ _).trans ((le_div_iff₀ (by positivity)).mpr ht.le)
    · apply (min_le_right _ _).trans
      have hm1 : (1:ℝ) ≤ m := by exact_mod_cast hm
      have hN' : (n:ℝ) ≤ (N:ℝ)+1 := by exact_mod_cast (show n ≤ N+1 by omega)
      gcongr
  have hu : 1 ≤ L * √((m:ℝ) / √(n:ℝ)) := by
    calc
      _ = (√δ)⁻¹ * √δ := (inv_mul_cancel₀ (by positivity)).symm
      _ ≤ _ := mul_le_mul (le_add_of_nonneg_left hD) (sqrt_le_sqrt hd')
        (by positivity) hL.le
  apply (outside_window hm hH hD (show D ≤ L from le_add_of_nonneg_right (by positivity))
    (hf n hn) (hs n hn) (hz n hn) hC hu).trans
  exact pow_le_pow_left₀ (by positivity)
    (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)) _

end A002956.PolarEnvelope
