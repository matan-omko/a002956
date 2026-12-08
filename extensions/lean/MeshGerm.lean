import AdaptiveNorm
import SharpElementary

namespace A002956.Power.Gevrey
open Elementary Real Finset EvenStep
noncomputable section
variable {g d m h q : ℕ}

def routed (g d h : ℕ) (z : ℂ) : ℕ → ℕ → ℂ
  | 0, s => germ g d s z
  | j+1, s => (routed g d h z j (s+h)-routed g d h z j s) / h

def meshGerm (g d h : ℕ) (z : ℂ) :=
  ∑ i ∈ range (d+1),
    ((EvenStep.coeff h (Deep.coeff g) i : ℝ) : ℂ)*routed g d h z i 0

def meshLocal (g d h q : ℕ) :=
  prefactor g q * act (stencil h (Deep.coeff g) d) (Deep.basis g d) q

private theorem node_window (hg : 0 < g) (hh : g*h ≤ 3*m) {i : ℕ} (hi : g+2*i ≤ m) :
    ‖((i*h:ℕ):ℂ)‖ ≤ window g m := by
  rw [Complex.norm_natCast,window,le_div_iff₀ (by positivity)]
  have h1 : i * (g*h) ≤ i * (3*m) := Nat.mul_le_mul_left _ hh
  have h2 : 3*i*m ≤ 2*m*m := Nat.mul_le_mul_right _ (by omega)
  exact_mod_cast (show i*h*g ≤ 2*m^2 by nlinarith)

theorem mesh_diff (hg : 0 < g) (hd : g+2*d ≤ m) (hh : g*h ≤ 3*m) :
    DifferentiableOn ℂ (meshGerm g d h) (Metric.closedBall 0 (radius g m)) := by
  intro z hz'
  have hz : ‖z‖ ≤ radius g m := by simpa using (Metric.mem_closedBall.mp hz')
  have H (i s : ℕ) (hs : i+s ≤ d) :
      DifferentiableAt ℂ (fun w => routed g d h w i (s*h)) z := by
    induction i generalizing s with
    | zero =>
      exact germ_diff d hg (differentiableAt_const ((s*h:ℕ):ℂ)) differentiableAt_id
        (disk hg (by omega) (node_window hg hh (by omega)) hz).1
    | succ i ih =>
      simpa only [routed,add_mul,one_mul] using
        ((ih (s+1) (by omega)).sub (ih s (by omega))).div_const (h:ℂ)
  apply DifferentiableAt.differentiableWithinAt
  unfold meshGerm
  apply DifferentiableAt.sum
  intro i hi
  apply (differentiableAt_const _).mul
  simpa only [zero_mul] using H i 0 (by have := mem_range.mp hi; omega)

theorem mesh_bound (hg : 0 < g) (hd : g+2*d ≤ m) (hl : m ≤ g*h) (hh : g*h ≤ 3*m)
    (z : ℂ) (hz : ‖z‖ ≤ radius g m) :
    ‖meshGerm g d h z‖ ≤ exp (13*(m:ℝ)) * (|lead g| * 18^m) := by
  have H (i s : ℕ) (hs : i+s ≤ d) :
      ‖routed g d h z i (s*h)‖ ≤ (2/(h:ℝ))^i * (|lead g| * 18^m) := by
    induction i generalizing s with
    | zero =>
      rw [routed,pow_zero,one_mul]
      exact germ_bound hg hd (node_window hg hh (by omega)) hz
    | succ i ih =>
      rw [routed,norm_div,Complex.norm_natCast,← Nat.succ_mul]
      apply (div_le_div_of_nonneg_right ((norm_sub_le _ _).trans
        (add_le_add (ih (s+1) (by omega)) (ih s (by omega)))) (Nat.cast_nonneg h)).trans_eq
      rw [pow_succ]
      ring
  apply (norm_sum_le _ _).trans
  apply (sum_le_card_nsmul _ _ (exp (12*(m:ℝ)) * (|lead g| * 18^m)) ?_).trans
  · rw [card_range,nsmul_eq_mul]
    have hc : ((d+1:ℕ):ℝ) ≤ exp (m:ℝ) := le_trans
      (by exact_mod_cast (show d+1 ≤ m+1 by omega)) (Real.add_one_le_exp _)
    apply (mul_le_mul_of_nonneg_right hc (by positivity)).trans_eq
    rw [←mul_assoc,←exp_add]
    congr 2
    ring
  · intro i hi
    rw [mem_range] at hi
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
    have hb := H i 0 (by omega)
    rw [zero_mul] at hb
    apply (mul_le_mul_of_nonneg_left hb (abs_nonneg _)).trans
    rw [←mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    simpa using coeff_amplification (j:=i) (u:=1) (h:=h) hg (by simpa using hl) (by omega : g+2*i ≤ m)

end
end A002956.Power.Gevrey
