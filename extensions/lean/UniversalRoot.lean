import UniformRoot
import UniformTail

/-! The first profile survives every perturbation negligible on its root scale. -/
namespace Tilt
open Filter Real
open scoped Topology

/-- No Gevrey estimate or explicit asymptotic equivalent is needed for B.
The admissible orders can lie in any subfilter of the filter at infinity. -/
theorem Law.uniform_root {x S : ℕ → ℝ} {L : ℝ} {l : Filter ℕ}
    {E : ℕ → ℕ → ℝ} {B : ℕ → ℝ} (h : Law x S L) (hl : l ≤ atTop)
    (hB : ∀ᶠ m in l, 0 ≤ B m)
    (hb : Tendsto (fun m => scale m * (B m)^((m:ℝ)⁻¹)) l (𝓝 0))
    (he : ∀ᶠ m in l, ∀ N, 0 < N → 0 ≤ E m N ∧
      |2 * E m N - tail (mass x S m) N| ≤ 2 * B m)
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ m in l, ∀ N, 0 < N →
      |scale m * (E m N)^((m:ℝ)⁻¹) - curve L (scale m * x N)| < ε := by
  have hq : Tendsto (fun m : ℕ => (1/2:ℝ)^((m:ℝ)⁻¹)) l (𝓝 1) := by
    simpa only [Real.rpow_zero] using (tendsto_const_nhds (x := (1/2:ℝ))).rpow
      ((tendsto_natCast_atTop_atTop (R := ℝ)).mono_left hl).inv_tendsto_atTop
      (Or.inl (by norm_num))
  have hu := hb.add (((tendsto_const_nhds (x := (1:ℝ))).sub hq).mul_const L)
  rw [sub_self, zero_mul, add_zero] at hu
  filter_upwards [(eventually_gt_atTop 1).filter_mono hl,hB,he,
    (h.uniform_moving (ε/2) (half_pos hε)).filter_mono hl,
    hu.eventually_lt_const (half_pos hε)] with m hm hmB hE ht hu'
  intro N hN
  obtain ⟨hpos,hd⟩ := hE N hN
  have hs := root_stability (d := (B m)^((m:ℝ)⁻¹)) (f := curve L (scale m * x N)) hm
    (Real.rpow_nonneg hmB _) hpos (h.tail_nonnegative m N)
    (by rwa [Real.rpow_inv_natCast_pow hmB (by omega : m ≠ 0)])
    (curve_pos h.hL).le (curve_le h.hL)
  exact hs.trans_lt (by linarith [ht N hN])

end Tilt
