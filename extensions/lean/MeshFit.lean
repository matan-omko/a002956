import MeshGerm

namespace A002956.Power.Gevrey
open EvenStep Polynomial Filter Asymptotics Finset
noncomputable section
variable {g d m h q : ℕ}

private theorem dropped (hg : 0 < g) (d : ℕ) (p : ℚ[X]) :
    act (X^(d+1)*p) (partitionPart g) =O[atTop] Deep.unitRate g (d+1) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    refine (hp.add hq).congr_left fun n => ?_
    simp only [mul_add,map_add,LinearMap.add_apply,Pi.add_apply]
  | monomial j a =>
    have hb : delta (partitionPart g) (d+1+j) =O[atTop] Deep.unitRate g (d+1+j) := by
      simpa only [Int.add_zero,Int.toNat_natCast] using Deep.local_diff hg (d+1+j) 0
    rw [←C_mul_X_pow_eq_monomial,mul_left_comm,←pow_add]
    apply ((hb.trans (Deep.unit_mono g (by omega : d+1 ≤ d+1+j))).const_mul_left (a:ℝ)).congr_left
    intro n
    rw [act_monomial]

private theorem switch (hg : 0 < g) (d : ℕ) (p : ℚ[X]) :
    (fun q => act p (partitionPart g) q - act p (Deep.basis g d) q)
      =O[atTop] Deep.unitRate g (d+1) := by
  have H (j s : ℕ) : (fun q => delta (partitionPart g) j (q+s) -
      delta (Deep.basis g d) j (q+s)) =O[atTop] Deep.unitRate g (d+1) := by
    induction j generalizing s with
    | zero => exact Deep.replace_shift hg s
    | succ j ih =>
      refine ((ih (s+1)).sub (ih s)).congr_left fun q => ?_
      simp only [delta,Nat.add_assoc]
      ring
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    refine (hp.add hq).congr_left fun n => ?_
    simp only [map_add,LinearMap.add_apply,Pi.add_apply]
    ring
  | monomial j a =>
    rw [←C_mul_X_pow_eq_monomial]
    refine ((H j 0).const_mul_left (a:ℝ)).congr_left fun n => ?_
    simp only [act_monomial,Nat.add_zero,mul_sub]

theorem mesh_fit {a : ℕ → ℕ → ℝ} (ha : Local a) (hg : 0<g) (d : ℕ) (hh : 0<h) :
    Fit (meshLocal g d h) (a g) d := by
  obtain ⟨p,hp⟩ := EvenStep.transfer hh (Deep.coeff g) d
  have hb := dropped hg d p
  rw [←hp,map_sub] at hb
  have he := normalize_rate hg (hb.add (switch hg d (stencil h (Deep.coeff g) d)))
  apply (ha g hg d).transfer
  refine he.congr_left fun q => ?_
  simp only [meshLocal,localValue,prefactor,LinearMap.sub_apply,Pi.sub_apply,act_trunc,stencil]
  ring

theorem mesh_eq (hg : 0 < g) (hq : g ≤ q) (d h : ℕ) :
    (meshGerm g d h ((1/Real.sqrt q:ℝ):ℂ)).re = meshLocal g d h q := by
  let x : ℝ := 1/Real.sqrt q
  have hq' : 0 < q := hg.trans_le hq
  have H (i s : ℕ) :
      (routed g d h x i s).re =
        prefactor g q * ((act (W h))^i) (Deep.basis g d) (q+s) := by
    induction i generalizing s with
    | zero =>
      have hrad : 23 ≤ (radicand g s x).re := by
        rw [show radicand g s x = (R g s x : ℂ) by
          generalize x = y
          simp [R,radicand,shift],Complex.ofReal_re]
        unfold x
        rw [R_eq hq',le_div_iff₀ (by positivity),Elementary.T,Nat.cast_add]
        linarith [show (g:ℝ) ≤ q by exact_mod_cast hq, Nat.cast_nonneg (α:=ℝ) s]
      rw [routed,germ_real d hrad,pow_zero,Module.End.one_apply,prefactor,shape_eq_of_le hg hq]
    | succ i ih =>
      rw [routed,←Complex.ofReal_natCast,Complex.div_ofReal_re,Complex.sub_re,ih,ih,
        pow_succ',Module.End.mul_apply,act_W,Nat.add_assoc,←mul_sub,mul_div_assoc]
  simp only [meshLocal,meshGerm,act_stencil,Complex.re_sum,Complex.mul_re,
    Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,mul_sum]
  refine sum_congr rfl fun i _ => ?_
  have H0 := H i 0
  rw [Nat.add_zero] at H0
  unfold x at H0
  rw [H0,mul_left_comm]

end
end A002956.Power.Gevrey
