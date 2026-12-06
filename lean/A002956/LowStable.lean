import A002956.LowOne

namespace A002956.Low
open Real Descent Elementary Finset
noncomputable section
variable {n j k : ℕ}

/-- Rationalizing the small exponent avoids subtracting two large square roots. -/
def stableTerm (d : ℝ) (j : ℕ) : ℝ :=
  let u := (j:ℝ)-1/24
  let R := √(1+u*d^2)
  exp (c*u*d/(1+R)) * (1-d/(c*R)) / (1+u*d^2)

private theorem stable_term (hn : 1 ≤ n) (j : ℕ) :
    ((n:ℝ)*10/11) * (oneWeight j * exp (X 1 (n+j)-c*√n) * (1-1/X 1 (n+j)) /
      (4*√3*((n:ℝ)+j-1/24))) =
    (5*√3/66) * (oneWeight j * stableTerm (1/√n) j) := by
  let u := (j:ℝ)-1/24
  let d := 1/√n
  let R := √(1+u*d^2)
  have h1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  have h2 := Nat.cast_nonneg (α:=ℝ) j
  have np : 0 < (n:ℝ) := by linarith
  have sp := sqrt_pos.mpr np
  have hp : 0 < (n:ℝ)+u := by unfold u; linarith
  have hu : (n:ℝ)*(1+u*d^2) = (n:ℝ)+u := by
    unfold d
    rw [div_pow,sq_sqrt np.le]
    field_simp
  have hr : 0 < 1+u*d^2 := pos_of_mul_pos_right (by rw [hu]; exact hp) np.le
  have rp : 0 < R := sqrt_pos.mpr hr
  have hX : X 1 (n+j) = c * (√n * R) := by
    unfold X T c
    rw [Nat.cast_one,one_mul,Nat.cast_add,show 24*((n:ℝ)+j)-1=24*((n:ℝ)+u) by unfold u;ring,
      ←hu,sqrt_mul (by norm_num : (0:ℝ)≤24),sqrt_mul np.le]
    unfold R
    ring
  have hdiff : X 1 (n+j)-c*√n = c*u*d/(1+R) := by
    rw [hX,eq_div_iff (by positivity : (1:ℝ)+R ≠ 0)]
    have hR : R^2=1+u*d^2 := sq_sqrt hr.le
    have hd : √n*d=1 := by unfold d; field_simp
    calc
      _ = c*√n*(R^2-1) := by ring
      _ = c*u*d*(√n*d) := by rw [hR]; ring
      _ = _ := by rw [hd,mul_one]
  have hrec : 1/X 1 (n+j) = d/(c*R) := by
    rw [hX]; unfold d; rw [div_div]; ring
  have hf : ((n:ℝ)*10/11)/(4*√3*((n:ℝ)+j-1/24)) = (5*√3/66)/(1+u*d^2) := by
    rw [show (n:ℝ)+j-1/24=(n:ℝ)+u by unfold u;ring,←hu]
    field_simp
    linear_combination -220 * (n:ℝ) * (1+u*d^2) * sq_sqrt (by norm_num : (0:ℝ)≤3)
  rw [hdiff,hrec]
  let v := oneWeight j * exp (c*u*d/(1+R)) * (1-d/(c*R))
  calc
    _ = (((n:ℝ)*10/11)/(4*√3*((n:ℝ)+j-1/24))) * v := by unfold v; ring
    _ = _ := by rw [hf]; unfold v stableTerm; dsimp only; unfold R d u; ring

theorem stable_eleven (hk : 0<k) :
    F (11^k) / Z (11^k) =
    (5*√3/66) * ∑ j ∈ range 5, oneWeight j * stableTerm (1/√(↑(11^k:ℕ))) j := by
  have hφ : ((11^(k-1)*(11-1):ℕ):ℝ) = (↑(11^k:ℕ):ℝ)*10/11 := by
    have h11 : (11:ℕ)^k = 11^(k-1)*11 := by rw [← pow_succ, Nat.sub_add_cancel hk]
    rw [h11]
    norm_num
    ring
  rw [one_F_prime_power (by decide : Nat.Prime 11) (by decide) hk, hφ,mul_sum,mul_sum]
  exact sum_congr rfl fun j _ => stable_term (one_le_pow₀ (by decide : 1 ≤ (11:ℕ))) j

end
end A002956.Low
