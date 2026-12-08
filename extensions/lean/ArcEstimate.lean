import IntegerArc
import HalfArcBounds

namespace A002956.ArcBessel
open Real Circle
noncomputable section

def discrepancy (ν z : ℝ) := halfArc ν z - π * series ν z

lemma estimate_step {ν z : ℝ} (hν : 0 < ν) (hz : 1 ≤ z)
    (hm : HasSum (term (ν-1) z) (series (ν-1) z)) :
    |discrepancy (ν+1) z| ≤ |discrepancy (ν-1) z| + 2*ν/z * |discrepancy ν z| + 2 := by
  have hp : 0 < z := by linarith
  have h : discrepancy (ν+1) z = discrepancy (ν-1) z - 2*ν/z * discrepancy ν z +
      2/z * sin (ν*(π/2)) := by
    unfold discrepancy
    rw [← series_recurrence hν hp hm]
    field_simp
    rw [show ν*π/2 = ν*(π/2) by ring]
    linarith [arc_recurrence ν z]
  rw [h]
  refine (abs_add_le _ _).trans (add_le_add ((abs_sub _ _).trans ?_) ?_)
  · rw [abs_mul,abs_of_pos (by positivity : 0 < 2*ν/z)]
  · rw [abs_mul,abs_of_pos (by positivity : 0 < 2/z)]
    exact (mul_le_of_le_one_right (by positivity) (abs_sin_le_one _)).trans
      ((div_le_iff₀ hp).mpr (by linarith))

lemma three_halves {z : ℝ} (hz : 1 ≤ z) : |discrepancy (3/2) z| ≤ 10 := by
  have hp : 0 < z := by linarith
  have hm : HasSum (term (1/2-1) z) (series (1/2-1) z) := by
    rw [show (1:ℝ)/2-1 = -(1/2) by norm_num]
    exact (sum_neg_half hp).summable.hasSum
  have he := estimate_step (by norm_num : (0:ℝ)<1/2) hz hm
  rw [show (1:ℝ)/2+1 = 3/2 by norm_num,show (1:ℝ)/2-1 = -(1/2) by norm_num] at he
  have hd : 2*(1/2)/z ≤ 1 := (div_le_iff₀ hp).mpr (by linarith)
  exact he.trans ((add_le_add (add_le_add (half_errors hz).2
    (mul_le_mul hd (half_errors hz).1 (abs_nonneg _) zero_le_one)) le_rfl).trans (by norm_num))

def weighted (u x ν : ℝ) := u^ν * |discrepancy ν (u*x)|

lemma weighted_step {u x ν : ℝ} (hu : 0 < u) (hu' : u ≤ 1)
    (hz : 1 ≤ u*x) (hv : 1 ≤ ν) (hx : ν ≤ x) :
    weighted u x (ν+1) ≤ weighted u x (ν-1) + 2 * weighted u x ν + 2 := by
  have hv' : 0 < ν := by linarith
  have hx' : 0 < x := by linarith
  have h : u^(ν+1) * (2*ν/(u*x)) ≤ 2 * u^ν := by
    rw [rpow_add_one hu.ne']
    calc
      _ = 2 * u^ν * (ν/x) := by field_simp; ring
      _ ≤ _ := mul_le_of_le_one_right (by positivity) ((div_le_one hx').mpr hx)
  unfold weighted
  apply (mul_le_mul_of_nonneg_left (estimate_step hv' hz
    (series_hasSum (by linarith))) (by positivity : 0 ≤ u^(ν+1))).trans
  rw [mul_add,mul_add,← mul_assoc (u^(ν+1)) (2*ν/(u*x)),← mul_assoc 2 (u^ν)]
  exact add_le_add (add_le_add
    (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_ge hu hu' (by linarith)) (abs_nonneg _))
    (mul_le_mul_of_nonneg_right h (abs_nonneg _)))
    (mul_le_of_le_one_left (by norm_num) (Real.rpow_le_one hu.le hu' (by linarith)))

lemma weighted_bound {u x : ℝ} (hu : 0 < u) (hu' : u ≤ 1) (hz : 1 ≤ u*x)
    (k : ℕ) (hx : (k:ℝ)/2 ≤ x) :
    weighted u x (k/2) ≤ 10 * 2^k := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    by_cases hs : k < 4
    · have hb : |discrepancy (k/2) (u*x)| ≤ 10 := by
        interval_cases k
        · simpa only [Nat.cast_zero,zero_div] using
            ((zero_error (show 0 ≤ u*x by linarith)).trans (by norm_num : (2:ℝ) ≤ 10))
        · simpa only [Nat.cast_one] using ((half_errors hz).1.trans (by norm_num : (4:ℝ)≤10))
        · norm_num
          exact (one_error (show 0 ≤ u*x by linarith)).trans (by norm_num)
        · norm_num
          exact three_halves hz
      unfold weighted
      exact (mul_le_of_le_one_left (abs_nonneg _) (Real.rpow_le_one hu.le hu' (by positivity))).trans
        (hb.trans (le_mul_of_one_le_right (by norm_num) (one_le_pow₀ (by norm_num))))
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (show 4 ≤ k by omega)
    push_cast at hx ⊢
    have h1 := ih j (by omega) (by linarith)
    have h2 := ih (j+2) (by omega) (by push_cast;linarith)
    push_cast at h2
    have h := weighted_step (ν:=((j:ℝ)+2)/2) hu hu' hz
      (by linarith [Nat.cast_nonneg (α:=ℝ) j]) (by linarith)
    rw [show ((j:ℝ)+2)/2+1=(4+j)/2 by ring,show ((j:ℝ)+2)/2-1=j/2 by ring] at h
    rw [pow_add] at h2 ⊢
    linarith [one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n:=j)]

theorem arc_bessel {g : ℕ} {u x : ℝ} (hu : 0 < u) (hu' : u ≤ 1)
    (hz : 1 ≤ u*x) (hx : Polar.orderI g ≤ x) :
    |u^(Polar.orderI g) * (arc g (u*x) - π * series (Polar.orderI g) (u*x))| ≤
      40 * 2^g := by
  have he : ((g+2:ℕ):ℝ)/2 = Polar.orderI g := by unfold Polar.orderI; push_cast; ring
  have h := weighted_bound hu hu' hz (g+2) (he.trans_le hx)
  rw [he,pow_add] at h
  rw [abs_mul,abs_of_pos (by positivity : 0<u^(Polar.orderI g))]
  exact h.trans_eq (by ring)

end
end A002956.ArcBessel
