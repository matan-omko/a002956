import Moving
import Drift

/-! Passing a moving lower cutoff through a change of order. -/
namespace Tilt
noncomputable section
open Real Filter
open scoped Topology
variable {x S : ℕ → ℝ} {m i N : ℕ} {u v a L t : ℝ}

theorem Law.band_le (h : Law x S L) (hu : 0 < u)
    (hu' : u < exp 1 * L) (hv : exp 1 * L < v) :
    ∀ᶠ i in atTop, ∀ B : ℝ, 0 ≤ B →
      (∀ n, Inside x i u v n → mass x S i n ≤ B) → moment x S i ≤ B := by
  filter_upwards [h.focus one_pos hu (by simpa) (by simpa), h.pos,
    eventually_gt_atTop 1] with i hf hp hi B hb hc
  have hk : k 1 i = i := by simp [k]
  rw [hk] at hf
  have he := hf (norm i i B) (norm_nonneg hi _ hb) (fun n hn =>
    norm_mono hi _ (h.nn i _) (hc n hn))
  have hi' : 0 < i := by omega
  rw [peak,norm_self hi,norm_self hi] at he
  exact (Real.rpow_le_rpow_iff hp.le hb (by positivity : 0 < (i:ℝ)⁻¹)).mp
    (le_of_mul_le_mul_left he (scale_pos hi))

theorem Law.raw_uncap (h : Law x S L) (ha : 0 < a) (hv : exp 1 * L < v)
    {N : ℕ → ℕ} (hN : Tendsto (fun m => x (N m) / w m) atTop (𝓝 t))
    (ht : t < exp 1 * L * a) :
    ∀ᶠ m in atTop,
      (v / scale (j a m)) ^ ((m:ℝ)-(j a m:ℝ)) * moment x S (j a m) ≤
        tail (mass x S m) (N m) := by
  have hL := h.hL
  obtain ⟨u,hu,hu'⟩ := exists_between
    (max_lt (by positivity : 0 < exp 1 * L) ((div_lt_iff₀ ha).mpr ht))
  have hu0 := (le_max_left _ _).trans_lt hu
  have htu := (div_lt_iff₀ ha).mp ((le_max_right _ _).trans_lt hu)
  have hv' := (mul_pos (exp_pos 1) hL).trans hv
  filter_upwards [h.bounded, (j_top ha).eventually (h.band_le hu0 hu' hv),
    (j_top ha).eventually (eventually_gt_atTop 1),j_gt ha,
    hN.eventually_lt (drift_ratio ha hu0) htu,eventually_gt_atTop 1]
    with m hb hf hi hm hn hm'
  have hw := w_pos hm'
  have hs := scale_pos hi
  have hn' : x (N m) < u / scale (j a m) := (div_lt_div_iff_of_pos_right hw).mp hn
  have hpos : 0 < v / scale (j a m) := div_pos hv' hs
  let D := v / scale (j a m)
  have hp := h.tail_nn hb (N m)
  rw [Real.rpow_sub hpos,Real.rpow_natCast,Real.rpow_natCast,div_mul_eq_mul_div,
    div_le_iff₀ (by positivity),mul_comm (_ ^ m),← le_div_iff₀ (pow_pos hpos m)]
  apply hf _ (by positivity)
  intro n hc
  have hnn : N m ≤ n := by
    by_contra! hbad
    have hh := (h.mono hbad.le).trans hn'.le
    exact (not_le.mpr hc.1) (by simpa [mul_comm] using (le_div_iff₀ hs).mp hh)
  have hx : x n ≤ D := (le_div_iff₀ hs).mpr (by simpa [mul_comm] using hc.2.le)
  have hnm := h.to_tail hb hnn
  have hy := h.hx n
  have hd : 0 < D := hpos
  rw [le_div_iff₀ (by positivity)]
  change mass x S (j a m) n * D ^ m ≤ tail (mass x S m) (N m) * D ^ j a m
  calc
    _ = mass x S m n * x n ^ (j a m - m) * D ^ m := by
      simp only [mass]
      rw [show x n ^ j a m = x n ^ m * x n ^ (j a m - m) from
        (by rw [← pow_add,Nat.add_sub_of_le hm.le])]
      ring
    _ ≤ tail (mass x S m) (N m) * D ^ (j a m - m) * D ^ m :=
      mul_le_mul_of_nonneg_right (mul_le_mul hnm (pow_le_pow_left₀ hy hx _)
        (by positivity) hp) (by positivity)
    _ = _ := by rw [mul_assoc,← pow_add,Nat.sub_add_cancel hm.le]

end
end Tilt
