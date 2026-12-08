import Multipliers

/-! # Positive semidefinite lcm kernels

On the finite divisors of m the zeta change of coordinates diagonalizes
the kernel by congruence. Its diagonal consists of the local signed masses.
-/

namespace Minimax.Dictionary
open Finset

variable {u r : ℕ → ℝ} {m : ℕ}

/-- Positive semidefiniteness on every finite subset of the positive integers. -/
def LcmPSD (u : ℕ → ℝ) : Prop :=
  ∀ t : Finset ℕ, 0 ∉ t → ∀ v : ℕ → ℝ,
    0 ≤ ∑ i ∈ t, ∑ j ∈ t, v i * v j * u (i.lcm j)

/-- The lcm form in divisor-sum coordinates. -/
theorem lcm_form {t : Finset ℕ} (ht : ∀ i ∈ t, i ∣ m)
    (hr : ∀ d, d ∣ m → Survival m r d = u d) (v : ℕ → ℝ) :
    (∑ i ∈ t, ∑ j ∈ t, v i * v j * u (i.lcm j)) =
      ∑ k ∈ m.divisors, r k * (∑ i ∈ t, if i ∣ k then v i else 0)^2 := by
  let z (k i : ℕ) := if i ∣ k then v i else 0
  trans ∑ i ∈ t, ∑ k ∈ m.divisors, ∑ j ∈ t, r k * (z k i * z k j)
  · apply sum_congr rfl
    intro i hi
    rw [sum_comm (s := m.divisors)]
    apply sum_congr rfl
    intro j hj
    rw [← hr _ (Nat.lcm_dvd (ht i hi) (ht j hj)), Survival, mul_sum]
    apply sum_congr rfl
    intro k _
    simp only [z,Nat.lcm_dvd_iff]
    by_cases h : i ∣ k <;> by_cases h' : j ∣ k <;> simp [h,h',mul_comm]
  rw [sum_comm]
  apply sum_congr rfl
  intro k _
  simp only [z,pow_two,sum_mul,mul_sum]
  exact sum_comm

/-- Transpose the signed mixture representation by the involution d ↦ m/d. -/
private theorem zeta_onto (hm : 0 < m) (f : ℕ → ℝ) :
    ∃ v : ℕ → ℝ, ∀ k, k ∣ m → (∑ i ∈ m.divisors, if i ∣ k then v i else 0) = f k := by
  obtain ⟨w,hw⟩ := signed_mixture hm (fun d => f (m/d))
  refine ⟨fun i => w (m/i),fun k hk => ?_⟩
  have h := hw (m/k) (Nat.div_dvd_of_dvd hk)
  rw [Nat.div_div_self hk hm.ne', Survival, ← Nat.sum_div_divisors] at h
  refine Eq.trans (sum_congr rfl ?_) h
  intro i hi
  have e : m/k ∣ m/i ↔ i ∣ k := by
    rw [Nat.dvd_div_iff_mul_dvd (Nat.mem_divisors.mp hi).1, mul_comm i,
      ← Nat.dvd_div_iff_mul_dvd (Nat.div_dvd_of_dvd hk),Nat.div_div_self hk hm.ne']
  simp only [e]

theorem mixture_iff_lcmPSD : Mixture u ↔ LcmPSD u := by
  constructor
  · intro hu t h0 v
    let m := ∏ i ∈ t, i
    have hm : 0 < m := Nat.pos_of_ne_zero (prod_ne_zero_iff.mpr fun i hi h => h0 (h ▸ hi))
    obtain ⟨r,hr,h⟩ := hu m hm
    rw [lcm_form (t := t) (fun i hi => dvd_prod_of_mem id hi) h v]
    exact sum_nonneg fun k hk => mul_nonneg (hr k (Nat.mem_divisors.mp hk).1) (sq_nonneg _)
  · intro hu m hm
    obtain ⟨r,hr⟩ := signed_mixture hm u
    refine ⟨r,fun d hd => ?_,hr⟩
    obtain ⟨v,hv⟩ := zeta_onto hm (fun k => if k = d then 1 else 0)
    have h := hu m.divisors (by simp) v
    rw [lcm_form (t := m.divisors) (fun _ hi => (Nat.mem_divisors.mp hi).1) hr v,
      sum_eq_single_of_mem d (Nat.mem_divisors.mpr ⟨hd,hm.ne'⟩)] at h
    · simpa [hv d hd] using h
    · intro k hk hkd
      simp [hv k (Nat.mem_divisors.mp hk).1,hkd]

theorem contractive_iff_lcmPSD (D : Dictionary) (h : u 1 = 1) :
    D.ContractiveMultiplier u ↔ LcmPSD u :=
  (D.contractive_multiplier_iff h).trans mixture_iff_lcmPSD

end Minimax.Dictionary
