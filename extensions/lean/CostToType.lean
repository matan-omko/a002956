import BalancedRate

/-! A single correction independent of the order gives both hypotheses
of the sharp uniform type. The upper comparison only needs to hold
eventually, even though the supremum includes every positive input. -/
open Real Filter
noncomputable section
namespace A002956.PolarEnvelope
open Balanced

private theorem scaled_error {r : ℕ → ℕ → ℝ} {S : ℕ → ℝ} {C : ℝ}
    (hC : 0 ≤ C)
    (hr : ∀ m n : ℕ, 0 < m → 0 < n →
      |r m n - S n| ≤ (C * √((m:ℝ) / √(n:ℝ)))^m)
    {m : ℕ} (hm : 0 < m) (n : ℕ) :
    X n^m * |r m n - S n| ≤ (C * √(m:ℝ))^m := by
  by_cases hn : n = 0
  · rw [hn, X, Nat.cast_zero, sqrt_zero, sqrt_zero, zero_pow hm.ne', zero_mul]
    positivity
  have hn' : 0 < n := Nat.pos_of_ne_zero hn
  have he : X n * (C * √((m:ℝ) / √(n:ℝ))) = C * √(m:ℝ) := by
    rw [X, sqrt_div (by positivity)]
    have : 0 < √(√(n:ℝ)) := by positivity
    field_simp
  exact (mul_le_mul_of_nonneg_left (hr m n hm hn')
    (show 0 ≤ X n^m by unfold X; positivity)).trans_eq (by rw [← mul_pow, he])

/-- Finitely many exceptional n cost only a larger geometric constant. -/
private theorem absorb_initial {S F : ℕ → ℝ} (hF : ∀ n, 0 ≤ F n)
    (hu : ∀ᶠ n in atTop, 0 ≤ S n ∧ S n ≤ F n) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ m n : ℕ, 0 < m →
      X n^m * |S n| ≤ (L * √(m:ℝ))^m + X n^m * F n := by
  obtain ⟨N,hN⟩ := eventually_atTop.1 hu
  let f (n : ℕ) := X n * (|S n| + 1)
  have hf (n : ℕ) : 0 ≤ f n := by unfold f X; positivity
  let L := ∑ n ∈ Finset.range N, f n
  have hL : 0 ≤ L := Finset.sum_nonneg fun n _ => hf n
  refine ⟨L,hL,?_⟩
  intro m n hm
  have hx : 0 ≤ X n^m := by unfold X; positivity
  by_cases h : N ≤ n
  · obtain ⟨hs,hs'⟩ := hN n h
    rw [abs_of_nonneg hs]
    exact (mul_le_mul_of_nonneg_left hs' hx).trans (le_add_of_nonneg_left (by positivity))
  have hsum : f n ≤ L :=
    Finset.single_le_sum (f := f) (fun k _ => hf k) (Finset.mem_range.mpr (lt_of_not_ge h))
  have hm1 : 1 ≤ √(m:ℝ) := by
    exact Real.one_le_sqrt.mpr (by exact_mod_cast hm)
  have hs : |S n| ≤ (|S n| + 1)^m := by
    exact (le_add_of_nonneg_right zero_le_one).trans
      (le_self_pow₀ (le_add_of_nonneg_left (abs_nonneg _)) hm.ne')
  apply le_add_of_le_of_nonneg _ (mul_nonneg hx (hF n))
  calc
    X n^m * |S n| ≤ X n^m * (|S n|+1)^m := mul_le_mul_of_nonneg_left hs hx
    _ = (f n)^m := (mul_pow _ _ _).symm
    _ ≤ (L * √(m:ℝ))^m := pow_le_pow_left₀ (hf n)
      (hsum.trans (le_mul_of_one_le_right hL hm1)) _

/-- The uniform type requires one scalar correction. A single lower
estimate for each divisor in the specified band suffices at every order. -/
theorem estimates_of_correction {r : ℕ → ℕ → ℝ} {S V : ℕ → ℝ} {a C K : ℝ}
    (hC : 0 ≤ C)
    (hr : ∀ m n : ℕ, 0 < m → 0 < n →
      |r m n - S n| ≤ (C * √((m:ℝ) / √(n:ℝ)))^m)
    (hu : ∀ᶠ n in atTop, 0 ≤ S n ∧ S n ≤ exp (-(a * V n) + K * U (V n)))
    (hl : ∀ᶠ n in atTop, ∀ g : ℕ, g ∣ n → a * U (V n) ≤ g →
      (g:ℝ) ≤ 3*a * U (V n) → exp (-cost a n g - K * U (V n)) ≤ S n) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ c : ℝ, Estimates (fun m n => X n^m * |r m n|) V a D K c := by
  obtain ⟨L,hL,hS⟩ := absorb_initial (S := S) (F := fun n => exp (-(a * V n) + K * U (V n)))
    (fun _ => (exp_pos _).le) hu
  let M := C + L
  have hM : 0 ≤ M := by unfold M; positivity
  have hc : C ≤ M := le_add_of_nonneg_right hL
  have he : L ≤ M := le_add_of_nonneg_left hC
  have hc' : C ≤ 2*M := by linarith
  refine ⟨2*M,by positivity,fun c => ⟨?_,?_⟩⟩
  · filter_upwards [eventually_gt_atTop 0] with m hm
    intro n
    have hx : 0 ≤ X n^m := by unfold X; positivity
    have htri : |r m n| ≤ |r m n - S n| + |S n| := by
      simpa using abs_add_le (r m n - S n) (S n)
    calc
      _ ≤ X n^m * (|r m n - S n| + |S n|) := mul_le_mul_of_nonneg_left htri hx
      _ ≤ (C * √(m:ℝ))^m + ((L * √(m:ℝ))^m +
            X n^m * exp (-(a * V n) + K * U (V n))) := by
        rw [mul_add]
        exact add_le_add (scaled_error hC hr hm n) (hS m n hm)
      _ ≤ _ := by
        rw [← add_assoc]
        apply add_le_add_right
        calc
          _ ≤ (M * √(m:ℝ))^m + (M * √(m:ℝ))^m := by gcongr
          _ = 2 * (M * √(m:ℝ))^m := (two_mul _).symm
          _ ≤ 2^m * (M * √(m:ℝ))^m :=
            mul_le_mul_of_nonneg_right (le_self_pow₀ (by norm_num) hm.ne') (by positivity)
          _ = _ := by rw [← mul_pow, ← mul_assoc]
  · filter_upwards [hl] with n hn
    intro m g hm _ hg h₁ h₂
    have hx : 0 ≤ X n^m := by unfold X; positivity
    have ht : S n ≤ |r m n| + |r m n - S n| := by
      have h := abs_add_le (r m n) (S n - r m n)
      rw [add_sub_cancel, abs_sub_comm] at h
      exact (le_abs_self _).trans h
    apply (mul_le_mul_of_nonneg_left ((hn g hg h₁ h₂).trans ht) hx).trans
    rw [mul_add]
    exact add_le_add le_rfl ((scaled_error hC hr hm n).trans (by gcongr))

end A002956.PolarEnvelope
