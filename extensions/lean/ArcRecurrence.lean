import PolarExpansion
import PositiveBessel

/-! The difference between the positive half-arc and the Bessel series
has a simple inhomogeneous recurrence. Multiplication by the polar
root to the order makes the recurrence uniform even at small roots. -/
namespace A002956.ArcBessel
open Real PositiveStencil
noncomputable section

def halfArc (ν z : ℝ) := ∫ θ in (0:ℝ)..π/2, exp (z*cos θ) * cos (ν*θ)

def term (ν z : ℝ) (k : ℕ) :=
  (z/2)^ν * (z^2/4)^k / ((k.factorial:ℝ) * Gamma (ν+k+1))

def series (ν z : ℝ) := ∑' k, term ν z k

lemma gamma_rise {ν : ℝ} (h : 0 ≤ ν) (k : ℕ) :
    Gamma (ν+k+1) = Gamma (ν+1) * rise ν k := by
  induction k with
  | zero => simp [rise]
  | succ k ih =>
    rw [Nat.cast_succ,← add_assoc,Gamma_add_one (by positivity : ν+k+1 ≠ 0),ih,rise]
    ring

lemma series_sum {ν d x z : ℝ} (hv : 0 ≤ ν) (hd : 0 ≤ d) (hx : 0 ≤ x)
    (hz : z^2 = 4*d*x) :
    HasSum (term ν z) ((z/2)^ν / Gamma (ν+1) * kernel ν d x) := by
  apply ((coeff_summable hv hd x hx).hasSum.mul_left ((z/2)^ν / Gamma (ν+1))).congr_fun
  intro k
  dsimp only [term,coeff]
  rw [gamma_rise hv,hz,show 4*d*x/4 = d*x by ring,mul_pow]
  ring

lemma series_hasSum {ν z : ℝ} (hv : 0 ≤ ν) : HasSum (term ν z) (series ν z) :=
  (series_sum (z := z) (d:= z^2/4) (x:=1) hv (by positivity) zero_le_one
    (by ring)).summable.hasSum

lemma arc_recurrence (ν z : ℝ) :
    ν * halfArc ν z - z/2 * (halfArc (ν-1) z - halfArc (ν+1) z) =
      sin (ν*(π/2)) := by
  let f := fun θ : ℝ => exp (z*cos θ) * sin (ν*θ)
  let a := fun w θ : ℝ => exp (z*cos θ) * cos (w*θ)
  let df := fun θ => ν * a ν θ - z/2 * (a (ν-1) θ - a (ν+1) θ)
  have der : ∀ θ ∈ Set.uIcc 0 (π/2), HasDerivAt f (df θ) θ := by
    intro θ _
    have e := (((Real.hasDerivAt_cos θ).const_mul z).exp).mul
      (((hasDerivAt_id' θ).const_mul ν).sin)
    convert e using 1
    dsimp only [df,a]
    rw [sub_mul,add_mul,one_mul,Real.cos_sub,Real.cos_add]
    ring
  have ha : ∀ w, IntervalIntegrable (a w) MeasureTheory.volume 0 (π/2) :=
    fun _ => (by unfold a; fun_prop : Continuous _).intervalIntegrable _ _
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt der
    ((by unfold df a; fun_prop : Continuous df).intervalIntegrable _ _)
  unfold df at he
  rw [intervalIntegral.integral_sub ((ha _).const_mul _) (((ha _).sub (ha _)).const_mul _),
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,
    intervalIntegral.integral_sub (ha _) (ha _)] at he
  simpa [halfArc,a,f] using he

lemma term_recurrence {ν z : ℝ} (hν : 0 < ν) (hz : 0 < z) (k : ℕ) :
    term (ν-1) z (k+1) - 2*ν/z * term ν z (k+1) = term (ν+1) z k := by
  have hG := Gamma_pos_of_pos (show 0 < ν+k+1 by positivity)
  unfold term
  rw [Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ,
    show ν-1+(k+1:ℝ)+1 = ν+k+1 by ring,
    show ν+(k+1:ℝ)+1 = ν+k+1+1 by ring,
    show ν+1+(k:ℝ)+1 = ν+k+1+1 by ring,
    Gamma_add_one (by positivity : ν+k+1 ≠ 0),
    rpow_sub_one (by positivity : z/2 ≠ 0),rpow_add_one (by positivity : z/2 ≠ 0),pow_succ]
  field_simp
  ring

lemma series_recurrence {ν z : ℝ} (hν : 0 < ν) (hz : 0 < z)
    (hm : HasSum (term (ν-1) z) (series (ν-1) z)) :
    series (ν-1) z - 2*ν/z * series ν z = series (ν+1) z := by
  have h0 : term (ν-1) z 0 - 2*ν/z * term ν z 0 = 0 := by
    have hG := Gamma_pos_of_pos hν
    simp only [term,Nat.cast_zero,add_zero,sub_add_cancel,Nat.factorial_zero,
      Nat.cast_one,one_mul,pow_zero,mul_one,Gamma_add_one hν.ne',
      rpow_sub_one (by positivity : z/2 ≠ 0)]
    field_simp
    ring
  have h := (hasSum_nat_add_iff' 1).mpr
    (hm.sub ((series_hasSum (z:=z) hν.le).mul_left (2*ν/z)))
  rw [Finset.sum_range_one,h0,sub_zero] at h
  exact (h.congr_fun (g:=term (ν+1) z) (fun k => (term_recurrence hν hz k).symm)).tsum_eq.symm

end
end A002956.ArcBessel
