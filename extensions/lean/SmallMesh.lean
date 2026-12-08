import MeshAggregate

namespace A002956.Power.Gevrey
open EvenStep Elementary Finset Real Filter Asymptotics
noncomputable section
variable {g d m h i u : ℕ}

private theorem routed_eq (g d h i s : ℕ) (z : ℂ) :
    routed g d h z i (s*h) =
      diff (fun v => germ g d (v*h) z) i s / (h:ℂ)^i := by
  induction i generalizing s with
  | zero => simp [routed,diff]
  | succ i ih =>
    rw [routed,←Nat.succ_mul,ih,ih,diff,Nat.cast_succ,←sub_div,div_div,pow_succ]

private theorem in_window (hg : 0 < g) (hi : 2*i ≤ m)
    (hh : g*h ≤ m) (hu : g*(h*u) ≤ 3*m)
    {v : ℂ} (hv : ‖v‖ ≤ i*((u:ℝ)/2+1)) : ‖v*h‖ ≤ window g m := by
  rw [norm_mul,Complex.norm_natCast,window,le_div_iff₀ (by positivity)]
  have hf : (u/2+1:ℝ)*h*g ≤ 4*m := by
    have h1 : (g:ℝ)*h ≤ m := by exact_mod_cast hh
    have h2 : (g:ℝ)*(h*u) ≤ 3*m := by exact_mod_cast hu
    linarith [Nat.cast_nonneg (α:=ℝ) m]
  have hi' : (2:ℝ)*i ≤ m := by exact_mod_cast hi
  apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hv
    (Nat.cast_nonneg h)) (Nat.cast_nonneg g)).trans
  nlinarith [mul_le_mul_of_nonneg_left hf (Nat.cast_nonneg (α:=ℝ) i),
    mul_le_mul_of_nonneg_right hi' (Nat.cast_nonneg (α:=ℝ) m)]

theorem small_mesh_bound (hg : 0 < g) (hd : g+2*d ≤ m) (hp : 0 < h) (hh : g*h ≤ m)
    (z : ℂ) (hz : ‖z‖ ≤ radius g m) :
    ‖meshGerm g d h z‖ ≤ exp (13*(m:ℝ)) * (|lead g| * 18^m) := by
  let u := rounded m (g*h)
  have hu : 0 < u := rounded_pos (by omega) (Nat.mul_pos hg hp)
  have hl : m ≤ g*(h*u) := by rw [←Nat.mul_assoc]; exact rounded_lower m (Nat.mul_pos hg hp)
  have hu' : g*(h*u) ≤ 3*m := by
    rw [←Nat.mul_assoc]
    have ht : g*h*u < m+2*(g*h) := rounded_upper m (Nat.mul_pos hg hp)
    omega
  have H (i : ℕ) (hi : i ≤ d) :
      ‖routed g d h z i 0‖ ≤ (2/(h*u:ℝ))^i * (|lead g| * 18^m) := by
    have he := routed_eq g d h i 0 z
    rw [zero_mul,Nat.cast_zero] at he
    rw [he,norm_div,norm_pow,Complex.norm_natCast]
    have hb : ‖diff (fun v => germ g d (v*h) z) i 0‖ ≤
        |lead g| * 18^m * ((u:ℝ)/2)⁻¹^i := by
      apply diff_disk (by positivity)
      intro v hv
      have hw := in_window (i:=i) hg (by omega) hh hu' hv
      exact ⟨germ_diff d hg (differentiableAt_id.mul_const (h:ℂ)) (differentiableAt_const z)
        (disk hg (by omega) hw hz).1, germ_bound hg hd hw hz⟩
    apply (div_le_div_of_nonneg_right hb (by positivity)).trans_eq
    rw [mul_div_assoc,←div_pow, inv_div,div_div,mul_comm (u:ℝ) h,mul_comm]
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
    have hb := H i (by omega)
    apply (mul_le_mul_of_nonneg_left hb (abs_nonneg _)).trans
    rw [←mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    exact coeff_amplification hg hl (by omega)

end
end A002956.Power.Gevrey
