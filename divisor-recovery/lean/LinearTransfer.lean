import ArithmeticInfo
import AsymptoticMinimax
import LinearMinimax

/-!
# The first missing linear row

The admissible rows may form an infinite set. Each coefficient uses a finite
subset, so every candidate can be tested on arithmetic progressions. Removing
the representable part of the last coefficient reduces the full asymptotic
problem to the uniform approximation of one row, at every error level.
-/

namespace Minimax.Dictionary
open AsymptoticMinimax Filter Finset
noncomputable section

variable {D : Dictionary} {S : Set ℕ} {s m : ℕ} {a r : ℝ}
    {p c : ℕ → ℕ → ℝ} {f : ℕ → ℝ}

theorem Linear.periodic (hf : D.Linear S f) (h0 : 0 ∉ S) :
    ∃ t : ℕ, 0 < t ∧ Function.Periodic f t := by
  obtain ⟨s,v,hs,rfl⟩ := hf
  obtain ⟨t,ht,he⟩ := D.observe_periodic s.finite_toSet (fun h => h0 (hs h))
  refine ⟨t,ht,fun n => sum_congr rfl fun d hd => ?_⟩
  rw [D.observe_eq_iff.mp (he n) d hd]

variable (D)

theorem linear_feasible_iff (hp : Scale atTop p s) (hf : Fits atTop p s f c)
    (hm : 0 < m) (h0 : 0 ∉ S) (ha : a ≠ 0)
    (hlow : ∀ i < s, D.Linear S (c i))
    (htop : D.Linear S (fun n => c s n - a * D.w m n)) :
    (∃ u, Uses atTop p s u (fun _ => D.Linear S) ∧ AtMost atTop (p s) f u r) ↔
      ∃ v, D.Linear S v ∧ ∀ n, |a| * |D.w m n - v n| ≤ r := by
  have hc (i : ℕ) (hi : i ≤ s) : ∃ t : ℕ, 0 < t ∧ Function.Periodic (c i) t := by
    rcases hi.lt_or_eq with h | rfl
    · exact (hlow i h).periodic h0
    have he := (htop.mono (Set.subset_insert m S)).add
      ((D.linear_row (Set.mem_insert m S)).smul a)
    have h' : D.Linear (insert m S) (c i) := by
      convert he using 1
      ext n
      simp
    exact h'.periodic (by simp [hm.ne,h0])
  rw [approximation_iff hp hf (V := fun _ => D.Linear S)
    (fun b hb => recurrent_periodic hc (fun i hi => (hb i hi).periodic h0)),
    and_iff_right hlow]
  constructor
  · rintro ⟨v,hv,h⟩
    refine ⟨_,(hv.sub htop).smul a⁻¹,fun n => ?_⟩
    rw [← abs_mul, mul_sub, Pi.smul_apply, smul_eq_mul, mul_inv_cancel_left₀ ha,
      Pi.sub_apply, show a * D.w m n - (v n - (c s n - a * D.w m n)) = c s n - v n by ring]
    exact h n
  · rintro ⟨v,hv,h⟩
    refine ⟨_,htop.add (hv.smul a),fun n => ?_⟩
    simpa only [Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      show c s n - (c s n - a * D.w m n + a * v n) = a * (D.w m n - v n) by ring,
      abs_mul] using h n

/-- Every missing row imposes a positive error floor, whatever other rows
are available. -/
theorem linear_transfer_lower (hp : Scale atTop p s) (hf : Fits atTop p s f c)
    (hm : 0 < m) (h0 : 0 ∉ S) (hmiss : m ∉ S) (ha : a ≠ 0)
    (hlow : ∀ i < s, D.Linear S (c i))
    (htop : D.Linear S (fun n => c s n - a * D.w m n))
    (hr : ∃ u, Uses atTop p s u (fun _ => D.Linear S) ∧ AtMost atTop (p s) f u r) :
    |a| * D.radius m ≤ r := by
  obtain ⟨v,hv,h⟩ := (D.linear_feasible_iff hp hf hm h0 ha hlow htop).mp hr
  apply (le_div_iff₀' (abs_pos.mpr ha)).mp
  exact D.linear_lower hm hmiss hv (fun n _ => (le_div_iff₀' (abs_pos.mpr ha)).mpr (h n))


/-- Sharpness characterizes the availability of the proper unitary divisors. -/
theorem linear_transfer_iff (hp : Scale atTop p s) (hf : Fits atTop p s f c)
    (hm : 0 < m) (h0 : 0 ∉ S) (hmiss : m ∉ S) (ha : a ≠ 0)
    (hlow : ∀ i < s, D.Linear S (c i))
    (htop : D.Linear S (fun n => c s n - a * D.w m n)) :
    IsLeast {r | ∃ u, Uses atTop p s u (fun _ => D.Linear S) ∧ AtMost atTop (p s) f u r}
      (|a| * D.radius m) ↔
      ∀ d : ℕ, d ∣ m → d.Coprime (m / d) → d ≠ m → d ∈ S := by
  rw [← D.linear_sharp_iff hm hmiss]
  have H := D.linear_feasible_iff (r := |a| * D.radius m) hp hf hm h0 ha hlow htop
  simp only [mul_le_mul_iff_of_pos_left (abs_pos.mpr ha)] at H
  exact ⟨fun h => H.mp h.1, fun h => ⟨H.mpr h,
    fun _ hr => D.linear_transfer_lower hp hf hm h0 hmiss ha hlow htop hr⟩⟩

/-- The exact attained minimax constant for any separated scales. -/
theorem linear_transfer (hp : Scale atTop p s) (hf : Fits atTop p s f c)
    (hm : 0 < m) (h0 : 0 ∉ S) (hmiss : m ∉ S)
    (hu : ∀ d : ℕ, d ∣ m → d.Coprime (m / d) → d ≠ m → d ∈ S) (ha : a ≠ 0)
    (hlow : ∀ i < s, D.Linear S (c i))
    (htop : D.Linear S (fun n => c s n - a * D.w m n)) :
    IsLeast {r | ∃ u, Uses atTop p s u (fun _ => D.Linear S) ∧ AtMost atTop (p s) f u r}
      (|a| * D.radius m) :=
  (D.linear_transfer_iff hp hf hm h0 hmiss ha hlow htop).mpr hu

end
end Minimax.Dictionary
