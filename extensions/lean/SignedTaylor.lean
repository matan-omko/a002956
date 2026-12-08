import SignedGerm

/-! Pointwise Taylor bounds without any positivity restriction on the shift. -/
namespace A002956.Power.Gevrey
open Elementary Real Finset
noncomputable section
variable {g q t d L : ℕ} {s : ℝ}

theorem signed_disk (hg : 0 < g) (hl : g ≤ L) (hs : |s| ≤ window g L)
    (hq : 0 < q) (ht : g ≤ t) (he : (t:ℝ)=q+s) (hx : 2*(1/√(q:ℝ)) ≤ radius g L) :
    √((g:ℝ)*q) ≤ X g t ∧ prefactor g q * Polar.scale g t ≤ |lead g| * 18^L := by
  have hp : 0 < (q:ℝ) := by positivity
  have hs' : ‖(s:ℂ)‖ ≤ window g L := by simpa using hs
  have hx' : ‖((1/√(q:ℝ):ℝ):ℂ)‖ ≤ radius g L := by
    rw [Complex.norm_real,Real.norm_of_nonneg (by positivity)]
    linarith [show 0 ≤ 1/√(q:ℝ) by positivity]
  constructor
  · have h := (disk hg hl hs' hx').1
    rw [signed_radicand hq he,Complex.ofReal_re,le_div_iff₀ hp] at h
    have hm : 4*((g:ℝ)*q) ≤ (g:ℝ)*T g t := by
      linarith only [mul_le_mul_of_nonneg_left (show 4*(q:ℝ) ≤ T g t by linarith)
        (Nat.cast_nonneg (α:=ℝ) g)]
    have hf := Real.sqrt_le_sqrt hm
    rw [Real.sqrt_mul (by norm_num),show √(4:ℝ)=2 by norm_num] at hf
    unfold X
    nlinarith only [hf,mul_le_mul_of_nonneg_right Real.pi_gt_three.le
      (Real.sqrt_nonneg ((g:ℝ)*T g t))]
  · have h := germ_bound (d:=0) hg (by omega) hs' hx'
    have hb := (le_abs_self _).trans ((Complex.abs_re_le_norm _).trans h)
    rw [signed_germ hg hq ht he] at hb
    simpa [Deep.basis,Watson.series,Watson.coefficient_zero] using hb

theorem signed_taylor (hg : 0 < g) (hd : g+2*d ≤ L) (hs : |s| ≤ window g L) :
    ∃ a : ℕ → ℝ, (∀ i, |a i| ≤ |lead g| * 18^L * (radius g L)⁻¹^i) ∧
      ∀ q t : ℕ, 0 < q → g ≤ t → (t:ℝ) = q+s → 2*(1/√(q:ℝ)) ≤ radius g L →
        |prefactor g q * Deep.basis g d t - ∑ i ∈ range (d+1), a i * (1/√(q:ℝ))^i| ≤
          2*(|lead g| * 18^L)*((1/√(q:ℝ))/radius g L)^(d+1) := by
  have hl : 0 < L := by omega
  have hr : 0 < radius g L := by unfold radius; positivity
  have hs' : ‖(s:ℂ)‖ ≤ window g L := by simpa using hs
  have hf : DifferentiableOn ℂ (germ g d s) (Metric.closedBall 0 (radius g L)) := by
    intro z hz
    have hz' : ‖z‖ ≤ radius g L := by simpa using (Metric.mem_closedBall.mp hz)
    exact (germ_diff d hg (differentiableAt_const (s:ℂ)) differentiableAt_id
      (disk hg (by omega) hs' hz').1).differentiableWithinAt
  obtain ⟨a,ha,h⟩ := complexGermTail hr (by positivity : 0 ≤ |lead g| * 18^L)
    hf (fun _ hz => germ_bound hg hd hs' hz) d
  refine ⟨a,ha,fun q t hq ht he hx => ?_⟩
  rw [← signed_germ hg hq ht he]
  exact h _ (by positivity) hx

end
end A002956.Power.Gevrey
