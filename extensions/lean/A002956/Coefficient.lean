import A002956.Euler

namespace A002956.Euler
open Finset Real LiftedParts Descent Elementary
noncomputable section

theorem sum_partSize (g s : ℕ) (f : ℕ → ℝ) :
    (∑ i : Fin s × Fin g, f (partSize i.1)) = g * ∑ j ∈ range s, f (j+1) := by
  have heq : (∑ i : Fin s, f (partSize i)) = ∑ j ∈ range s, f (j+1) := by
    unfold partSize
    rw [Fin.sum_univ_eq_sum_range (fun j => f (if j = 0 then s else j))]
    cases s with
    | zero => simp
    | succ s =>
      rw [sum_range_succ' (fun j => f (if j = 0 then s+1 else j)),sum_range_succ (fun j => f (j+1))]
      simp
  rw [Fintype.sum_prod_type,← heq,mul_sum]
  simp

def eulerBox (g s : ℕ) (x : ℝ) :=
  ∏ i : Fin s × Fin g, (1-x^(partSize i.1))⁻¹

theorem box_estimate (g s : ℕ) {x : ℝ} (hx : 0<x) (hx' : x<1) :
    (partitions g s:ℝ) * x^s ≤ eulerBox g s x := by
  simpa [partitions,eulerBox] using
    Sieve.colored_failures g s 0 0 0 ∅ (by simp) hx hx'

theorem box_log (g s : ℕ) {u : ℝ} (hu : 0<u) :
    0 < eulerBox g s (exp (-u)) ∧
    log (eulerBox g s (exp (-u))) + g*(1/2*log (1+2/u)) ≤ g*(Real.pi^2/6/u) := by
  have hp (i : Fin s × Fin g) : 0 < (1-exp (-u)^partSize i.1)⁻¹ :=
    inv_pos.mpr (sub_pos.mpr (pow_lt_one₀ (exp_pos _).le
      (exp_lt_one_iff.mpr (neg_lt_zero.mpr hu)) (size_pos i.1).ne'))
  refine ⟨prod_pos (fun i _ => hp i),?_⟩
  rw [eulerBox,Real.log_prod _ _ (fun i _ => (hp i).ne')]
  simp_rw [Real.log_inv]
  rw [sum_partSize g s (fun j => -Real.log (1-exp (-u)^j)),← mul_add]
  exact mul_le_mul_of_nonneg_left (log_bound s hu) (by positivity)

theorem coefficient_bound {g q : ℕ} (hg : 0<g) (hq : 0<q) (s : ℕ) :
    (partitions g s:ℝ) ≤ Z (g*q) * exp (((s:ℝ)-q)*t (g*q) g - g*(1/2*log (1+2/t (g*q) g))) := by
  have ht := t_pos (Nat.mul_pos hg hq) hg
  have hd := radius_mem (Nat.mul_pos hg hq) hg
  have h0 := hd.1
  obtain ⟨hp,he⟩ := box_log g s ht
  have hb := (le_div_iff₀ (pow_pos h0 s)).mpr (box_estimate g s hd.1 hd.2)
  apply hb.trans
  have hp' : 0 < eulerBox g s (radius (g*q) g) := hp
  apply Real.log_le_log_iff (by positivity) (mul_pos (zpos _) (exp_pos _)) |>.mp
  rw [Real.log_div hp'.ne' (by positivity),Real.log_pow,radius,Real.log_exp,
    Real.log_mul (zpos _).ne' (exp_pos _).ne',Z,Real.log_exp,Real.log_exp]
  linarith [optimum hg hq]

theorem coefficient_simple {g : ℕ} (hg : 0<g) (s : ℕ) :
    (partitions g s:ℝ) ≤ Z (g*s) := by
  by_cases hs : 0<s
  · apply (coefficient_bound hg hs s).trans
    apply mul_le_of_le_one_right (zpos _).le
    apply exp_le_one_iff.mpr
    rw [sub_self,zero_mul,zero_sub,neg_nonpos]
    have ht := t_pos (Nat.mul_pos hg hs) hg
    have hl := log_nonneg (show 1 ≤ 1+2/t (g*s) g by exact le_add_of_nonneg_right (by positivity))
    positivity
  · have : s=0 := by omega
    subst s
    have h := box_estimate g 0 (by norm_num : (0:ℝ)<1/2) (by norm_num)
    simpa [eulerBox,Z] using h

end
end A002956.Euler
