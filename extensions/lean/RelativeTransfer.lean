import PointwiseTail
import Recovery

/-! # From the ordinary error to the optimal error

A change of scale by at most a geometric factor only changes the
constant in the relative rate. No further estimate on the model enters. -/
namespace A002956.Joint
open Filter Real

/-- Absorb a geometric loss into the constant of the same rate. -/
theorem rate_absorb {s : ℕ} {A D H R : ℝ} (hs : 0 < s)
    (hA : 0 ≤ A) (hD : 0 ≤ D) (hR : 0 ≤ R) (h : H ≤ (2 + A^s) * R) :
    rate D s * H ≤ rate ((2+A)*D) s * R := by
  have h₂ : (2:ℝ) ≤ 2^s := by
    simpa only [pow_one] using pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hs
  have ha : 2 + A^s ≤ (2+A)^s :=
    (add_le_add h₂ (le_refl (A^s))).trans
      (pow_add_pow_le (by norm_num) hA hs.ne')
  refine (mul_le_mul_of_nonneg_left (h.trans (mul_le_mul_of_nonneg_right ha hR))
    (by unfold rate; positivity : 0 ≤ rate D s)).trans_eq ?_
  rw [rate, rate, ← mul_assoc, ← mul_pow, mul_comm (_ / _), ← mul_div_assoc, ← mul_assoc]

/-- Any pointwise approximation on the raw scale transfers to every
normalizer above both the minimax error and the elementary floor. -/
theorem raw_transfer {P : ℕ → ℕ → ℝ} {D : ℝ} (hD : 0 < D)
    (hp : ∀ᶠ s : ℕ in atTop, ∀ N : ℕ, 0 < N → ∀ n : ℕ, N ≤ n →
      |Z s n - P s n| ≤ rate D s * raw s N) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ s : ℕ in atTop, ∀ N : ℕ, 0 < N →
      ∀ R : ℝ, E s N ≤ R → (√(s:ℝ)/48)^s ≤ R → ∀ n : ℕ, N ≤ n →
        |Z s n - P s n| ≤ rate B s * R := by
  obtain ⟨C,hC,h⟩ := raw_estimate
  refine ⟨(2+48*C)*D,by positivity,?_⟩
  filter_upwards [hp,eventually_gt_atTop 0] with s hP hs N hN R hE hr n hn
  refine (hP N hN n hn).trans (rate_absorb hs (by positivity) hD.le
    ((E_nonneg s N).trans hE) ?_)
  have hG : (C * √(s:ℝ))^s ≤ (48*C)^s * R := by
    rw [show C * √(s:ℝ) = 48*C * (√(s:ℝ)/48) by ring, mul_pow]
    exact mul_le_mul_of_nonneg_left hr (by positivity)
  rw [add_mul]
  linarith only [(abs_le.mp (h s hs N)).1, hE, hG]

end A002956.Joint
