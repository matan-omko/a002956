import A002956.QuantBridge

namespace A002956.Low
open Real Descent Elementary Finset
noncomputable section
variable {n m p k : ℕ}

/-- Collect the five forward differences in the first row by argument. -/
def oneWeight : ℕ → ℝ
  | 0 => 441
  | 1 => -1813
  | 2 => 2805
  | 3 => -1932
  | 4 => 500
  | _ => 0

def oneRow (n : ℕ) : Prop := ∀ g ∈ rows, g ∣ n → g=1

theorem one_row_sum (h : oneRow n) (P : ℕ → ℕ → ℝ) :
    total (formulaRow P) n = (n.totient:ℝ) *
      ∑ j ∈ range 5, oneWeight j * P 1 (n+j) := by
  unfold total
  rw [sum_eq_single_of_mem 1 (by decide : 1∈rows)]
  · rw [formulaRow,if_pos (one_dvd n),Nat.div_one]
    congr 1
    norm_num [degree,moments,oneWeight,sum_range_succ,delta,Nat.add_assoc]
    ring
  · intro g hg hne
    exact if_neg (fun hd => hne (h g hg hd))

theorem one_E (h : oneRow n) : E n =
    (n.totient:ℝ) * ∑ j ∈ range 5, oneWeight j * partitionPart 1 (n+j) :=
  one_row_sum h partitionPart

/-- Scale the elementary term before exponentiating. -/
theorem one_term (n : ℕ) (hm : 1≤m) :
    elementaryPart 1 m / Z n =
      exp (X 1 m - c*√n) * (1-1/X 1 m) / (4*√3*((m:ℝ)-1/24)) := by
  have hv := normal (g:=1) (by decide) hm
  have hs : series 1 (X 1 m) = 1-1/X 1 m := by
    rw [← Watson.nine (g:=1) (by decide) _ (by
      have hm' : 0 < (m:ℝ) := by exact_mod_cast hm
      exact (sqrt_pos.mpr hm').trans_le (Polar.lower_x (by decide) hm))]
    exact Explicit.first_series _
  have ha := Leading.amplitude_one
  have hm' : 1 ≤ (m:ℝ) := by exact_mod_cast hm
  have hp : 0 < (m:ℝ) := by linarith
  rw [hs] at hv
  norm_num [B,colorOrder,T] at hv
  norm_num [Leading.amplitude,Leading.K,B,colorOrder] at ha
  rw [Z,exp_sub]
  have he : elementaryPart 1 m =
      lead 1 / (24*(m:ℝ)-1) * (1-1/X 1 m) * exp (X 1 m) := by
    apply (mul_left_inj' hp.ne').mp
    rw [hv]
    ring
  rw [he]
  have hh : lead 1 / (24*(m:ℝ)-1) = 1 / (4*√3*((m:ℝ)-1/24)) := by
    rw [show 24*(m:ℝ)-1 = 24*((m:ℝ)-1/24) by ring,← div_div]
    rw [div_eq_mul_one_div (lead 1) (24:ℝ),ha]
    simp only [div_eq_mul_inv,mul_inv_rev]
    ring
  rw [hh]
  ring

theorem one_F (hn : 1 ≤ n) (h : oneRow n) :
    F n / Z n = (n.totient:ℝ) *
      ∑ j ∈ range 5, oneWeight j * exp (X 1 (n+j) - c*√n) *
        (1-1/X 1 (n+j)) / (4*√3*((n:ℝ)+j-1/24)) := by
  rw [F,one_row_sum h,mul_div_assoc,sum_div]
  refine congrArg _ (sum_congr rfl fun j _ => ?_)
  rw [mul_div_assoc,one_term n (show 1≤n+j by omega), Nat.cast_add]
  ring

theorem one_prime_power (hp : p.Prime) (h9 : 9<p) (k : ℕ) : oneRow (p^k) := by
  intro g hg hd
  have hle := (mem_Icc.mp hg).2
  obtain ⟨j,_,rfl⟩ := (Nat.dvd_prime_pow hp).mp hd
  by_cases hj : j = 0
  · simp [hj]
  · have := Nat.le_self_pow hj p
    omega

theorem one_F_prime_power (hp : p.Prime) (h9 : 9<p) (hk : 0<k) :
    F (p^k) / Z (p^k) = ((p^(k-1)*(p-1):ℕ):ℝ) *
      ∑ j ∈ range 5, oneWeight j * exp (X 1 (p^k+j) - c*√(↑(p^k:ℕ))) *
        (1-1/X 1 (p^k+j)) / (4*√3*((↑(p^k:ℕ):ℝ)+j-1/24)) := by
  rw [one_F (Nat.one_le_iff_ne_zero.mpr (pow_ne_zero _ hp.ne_zero)) (one_prime_power hp h9 k),
    Nat.totient_prime_pow hp hk]

end
end A002956.Low
