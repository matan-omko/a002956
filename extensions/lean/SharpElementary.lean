import SharpRow

/-! Geometric Taylor remainder for a normalized row of the finite
elementary approximation, with its original unit spacing. -/

namespace A002956.Power.Gevrey
open Elementary Real Finset Filter Asymptotics
noncomputable section

theorem row_tail {a : ℕ → ℕ → ℝ} (ha : Local a) {g d L : ℕ}
    (hg : 0 < g) (hL : g + 2*d ≤ L) {x : ℝ} (hx : 0 ≤ x) (hx' : 2*x ≤ radius g L) :
    |(blend g d x).re - ∑ i ∈ range (d+1), a g i * x^i| ≤
      2 * (|lead g| * 72000^L) * (x / radius g L)^(d+1) := by
  have lp : 0 < L := by omega
  have hr : 0 < radius g L := by unfold radius; positivity
  obtain ⟨b,_,ht⟩ := complexGermTail hr (by positivity : 0 ≤ |lead g| * 72000^L)
    (blend_diff hg hL) (blend_bound hg hL) d
  have hfit : Fit (fun q : ℕ => (blend g d ((1/Real.sqrt q : ℝ) : ℂ)).re) b d := by
    refine isBigO_iff.mpr ⟨2*(|lead g| * 72000^L) / (radius g L)^(d+1), ?_⟩
    filter_upwards [parameter_limit.eventually (eventually_lt_nhds
      (show 0<radius g L/2 by linarith))] with q hq
    rw [Real.norm_eq_abs,Real.norm_of_nonneg (by positivity)]
    refine (ht _ (by positivity) (by linarith)).trans_eq ?_
    rw [div_pow]
    ring
  have eq : ∑ i ∈ range (d+1), a g i * x^i = ∑ i ∈ range (d+1), b i * x^i := by
    refine sum_congr rfl fun i hi => ?_
    rw [((ha g hg d).transfer (blend_error hg)).unique hfit (Nat.le_of_lt_succ (mem_range.mp hi))]
  rw [eq]
  exact ht x hx hx'

theorem blend_eq_elementary {g q L : ℕ} (hg : 0 < g) (hq : g ≤ q) :
    (blend g ((L-g)/2) ((1/Real.sqrt q:ℝ):ℂ)).re =
      frozen (Deep.elementary L) L g q := by
  let d := (L-g)/2
  let x : ℝ := 1/Real.sqrt q
  have hq' : 0 < q := hg.trans_le hq
  have H (i s : ℕ) :
      (diff (fun v => germ g d v x) i s).re =
        prefactor g q * delta (Deep.basis g d) i (q+s) := by
    induction i generalizing s with
    | zero =>
      have hrad : 23 ≤ (radicand g s x).re := by
        rw [show radicand g s x = (R g s x : ℂ) by
          generalize x = y
          simp [R,radicand,shift],Complex.ofReal_re]
        unfold x
        rw [R_eq hq',le_div_iff₀ (by positivity),T,Nat.cast_add]
        linarith [show (g:ℝ) ≤ q by exact_mod_cast hq, Nat.cast_nonneg (α:=ℝ) s]
      rw [diff,germ_real d hrad,delta,prefactor,shape_eq_of_le hg hq]
    | succ i ih =>
      rw [diff,Complex.sub_re,← Nat.cast_succ,ih,ih,delta,mul_sub,Nat.add_assoc]
  simp only [frozen, Deep.elementary, blend, Complex.re_sum, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  have H0 := H i 0
  rw [Nat.cast_zero, Nat.add_zero] at H0
  unfold d x prefactor at H0
  rw [H0,mul_left_comm]

/-- Explicit Taylor remainder for the frozen elementary row of Paper I. -/
theorem elementary_tail {a : ℕ → ℕ → ℝ} (ha : Local a) {g q L : ℕ}
    (hg : 0 < g) (hL : g ≤ L) (hq : g ≤ q)
    (hx : 2 * (1/Real.sqrt q) ≤ radius g L) :
    |frozen (Deep.elementary L) L g q -
      ∑ i ∈ range ((L-g)/2+1), a g i * (1/Real.sqrt q)^i| ≤
      2 * (|lead g| * 72000^L) * ((1/Real.sqrt q) / radius g L)^((L-g)/2+1) := by
  rw [← blend_eq_elementary hg hq]
  exact row_tail ha hg (by omega) (by positivity) hx

end
end A002956.Power.Gevrey
