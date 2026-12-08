import ArcEstimate

/-! Each finite polar arc represents the positive Bessel series up to an
absolute error. The exponential saving is uniform in all colors and saddles. -/
namespace A002956.ArcBessel
open Real Circle PositiveStencil Finset Elementary
noncomputable section

def replacement (g m : ℕ) : ℝ :=
  ∑ j ∈ range (polarDepth g), bessel g j (partitions g j) ((m:ℝ)-g/24)

variable {g j m : ℕ} {t x : ℝ}

lemma phase_eq (h : Saddle g m t x) (hj : 24*j < g) :
    t*x*(polarRoot g j)^2 = 8*π^2*PositiveStencil.mass g j := by
  have hg : 0 < (g:ℝ) := by exact_mod_cast h.gp
  rw [h.tx,Circle.c,(polar_root_bounds hj).2.2,PositiveStencil.mass]
  field_simp
  ring

lemma argument_sq (h : Saddle g m t x) (hj : 24*j < g) :
    (polarRoot g j * x)^2 = 4*base g j*((m:ℝ)-g/24) := by
  rw [base,show 4*(4*π^2*PositiveStencil.mass g j) = 2*(8*π^2*PositiveStencil.mass g j) by ring,← phase_eq h hj]
  calc
    _ = 2 * (x/2)*x*(polarRoot g j)^2 := by ring
    _ = _ := by rw [← h.bal]; ring

lemma scale_eq (h : Saddle g m t x) (hj : 24*j < g) (p : ℕ) :
    bessel g j p ((m:ℝ)-g/24) =
    amp g t * t * p * ((polarRoot g j)^(Polar.orderI g) * series (Polar.orderI g) (polarRoot g j*x)) := by
  have ht := h.tp
  have hx := h.xp
  have hu := (polar_root_bounds hj).1
  have hv : 0 ≤ Polar.orderI g := by unfold Polar.orderI; positivity
  have hd : 0 ≤ base g j := by have := mass_pos hj; unfold base; positivity
  have hy : 0 ≤ (m:ℝ)-g/24 := by
    apply nonneg_of_mul_nonneg_left _ ht
    rw [h.bal]; positivity
  have ha : amp g t * t = 2*π*(t/(2*π))^(Polar.orderI g) := by
    rw [amp,Polar.orderI,rpow_add_one (by positivity)]
    field_simp
  have he : t/(2*π) * polarRoot g j * (polarRoot g j*x/2) = 2*π * PositiveStencil.mass g j := by
    calc
      _ = (t*x*(polarRoot g j)^2)/(4*π) := by field_simp;ring
      _ = _ := by rw [phase_eq h hj]; field_simp;ring
  rw [bessel,PositiveStencil.scale,show PositiveStencil.order g = Polar.orderI g by unfold PositiveStencil.order Polar.orderI;ring,
    series,(series_sum hv hd hy (argument_sq h hj)).tsum_eq,ha,← he,
    Real.mul_rpow (by positivity) (by positivity),Real.mul_rpow (by positivity) (by positivity)]
  ring

lemma admissible (h : Saddle g m t x) (hj : 24*j < g) :
    1 ≤ polarRoot g j*x ∧ Polar.orderI g ≤ x := by
  have hg : 1 ≤ (g:ℝ) := by exact_mod_cast h.gp
  have hx : 2*(g:ℝ) ≤ x := by
    have ha : 2*Circle.c g ≤ x := by rw [← h.tx]; nlinarith [h.xp,h.small]
    unfold Circle.c at ha
    have hp : 4 ≤ π^2 := by nlinarith [Real.two_le_pi]
    nlinarith [mul_le_mul_of_nonneg_right hp (by linarith : 0 ≤ (g:ℝ))]
  obtain ⟨hu,hu',he⟩ := polar_root_bounds hj
  constructor
  · have hj' : 24*(j:ℝ)+1 ≤ g := by exact_mod_cast hj
    have hl : 1 ≤ polarRoot g j ^ 2 * g := by
      rw [he,sub_mul,div_mul_cancel₀ _ (by linarith : (g:ℝ)≠0)]
      linarith
    exact hl.trans (mul_le_mul (by nlinarith) (by linarith) (by positivity) hu.le)
  · unfold Polar.orderI
    linarith

lemma one_arc_error (h : Saddle g m t x) (hj : 24*j < g) (p : ℕ) :
    |amp g t * t * ((p:ℝ)*((polarRoot g j)^(Polar.orderI g)*arc g (polarRoot g j*x))) -
      π * bessel g j p ((m:ℝ)-g/24)| ≤
      amp g t * t * p * (40 * 2^g) := by
  have ht := h.tp
  have ha : 0 ≤ amp g t * t * p := by unfold amp; positivity
  obtain ⟨hu,hu',_⟩ := polar_root_bounds hj
  obtain ⟨hz,hx⟩ := admissible h hj
  have he := mul_le_mul_of_nonneg_left (arc_bessel (g:=g) hu hu' hz hx) ha
  rw [← abs_of_nonneg ha,← abs_mul] at he
  rw [scale_eq h hj]
  rw [abs_of_nonneg ha] at he
  convert he using 2
  ring
end
end A002956.ArcBessel
