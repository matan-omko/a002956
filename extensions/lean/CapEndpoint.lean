import PositiveCaps

namespace A002956.Correction
noncomputable section
open Finset PositiveStencil

theorem removed_ge {g b : ℕ} (hg : 0 < g) (hb : 0 < b) (x : Shear.Pos g b) :
    b ≤ removed x := by
  let i : Shear.Idx g b := (⟨b-1, by omega⟩, ⟨0,hg⟩)
  have hi : i.1.val + 1 = b := Nat.sub_add_cancel hb
  unfold removed
  apply le_trans _ (single_le_sum (fun j (_ : j ∈ (univ : Finset (Shear.Idx g b))) =>
    Nat.zero_le ((j.1.val+1)*((x j).val + if (x j).val < b/(j.1.val+1) then 1 else 0)))
    (mem_univ i))
  have hdiv : b/(i.1.val+1) = 1 := by rw [hi, Nat.div_self hb]
  have h := (x i).isLt
  have he : (x i).val + (if (x i).val < b/(i.1.val+1) then 1 else 0) = 1 := by split <;> omega
  rw [he, mul_one]
  exact hi.ge

theorem bessel_mono {g j p : ℕ} (hj : 24*j < g) {x y : ℝ} (hx : 0 ≤ x) (hy : x ≤ y) :
    bessel g j p x ≤ bessel g j p y := by
  have hg := mass_pos hj
  have hd : 0 ≤ base g j := by unfold base; positivity
  have hv : 0 ≤ order g := by unfold order; positivity
  have hs : 0 ≤ PositiveStencil.scale g j p := by
    by_cases hp : 0 < p
    · exact (scale_pos hj hp).le
    simp [PositiveStencil.scale, show p=0 by omega]
  apply mul_le_mul_of_nonneg_left _ hs
  exact (coeff_summable hv hd x hx).tsum_le_tsum
    (fun k => mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx hy k) (coeff_nonneg hv hd k))
    (coeff_summable hv hd y (hx.trans hy))

/-- Monotonicity removes the apparent upper-shift loss: the smallest
argument never exceeds q, by the cap at size b. -/
theorem cap_endpoint {m n g b j r : ℕ} (hn : 2*m^2 ≤ n) (hg : g ∈ rows m n)
    (hb : b ∈ defects m g) (hj : 24*j < g) (x : Shear.Pos g b) (hr : 48*(g*b*r)^2 ≤ n) :
    0 ≤ cap n j x ∧ (r:ℝ)^(steps x).length * cap n j x ≤
      2^(steps x).length * bessel g j (partitions g j) (center n g 0 0) := by
  obtain ⟨lo,hi⟩ := cap_bounds hn hg hb hj x hr
  obtain ⟨hp,hd,hl⟩ := row_mem hg
  have hx : 0 ≤ center n g b (removed x) :=
    le_trans (by positivity) (room hn hp hd hl (defect_le hb) (removed_le x))
  have hle : (b:ℝ) ≤ removed x :=
    by exact_mod_cast removed_ge hp (mem_Icc.mp (mem_filter.mp hb).1).1 x
  refine ⟨lo, hi.trans (mul_le_mul_of_nonneg_left (bessel_mono hj hx ?_) (by positivity))⟩
  unfold center
  push_cast
  linarith

end
end A002956.Correction
