import SieveFrame
import Mathlib.RingTheory.RootsOfUnity.Complex

namespace A002956.ColorSieve
open Finset Balance
noncomputable section

/-- Orthogonality on the g admissible residues. All weights are multiples of q. -/
theorem filter_weight {g q w : ℕ} {z : ℂ} (hz : IsPrimitiveRoot z (g*q)) (hw : q ∣ w) :
    ∑ j ∈ range g, (z^j)^w = if g*q ∣ w then (g:ℂ) else 0 := by
  have swap (j : ℕ) : (z^j)^w = (z^w)^j := by rw [← pow_mul,mul_comm,pow_mul]
  simp_rw [swap]
  by_cases h : g*q ∣ w
  · simp [(hz.pow_eq_one_iff_dvd _).mpr h,h]
  rw [if_neg h]
  have he : z^w ≠ 1 := mt (hz.pow_eq_one_iff_dvd _).mp h
  apply (mul_eq_zero.mp _).resolve_right (sub_ne_zero.mpr he)
  rw [geom_sum_mul,← pow_mul,mul_comm w g]
  exact sub_eq_zero.mpr ((hz.pow_eq_one_iff_dvd _).mpr (Nat.mul_dvd_mul_left g hw))

theorem character_average {g q b : ℕ} [Fintype (Balance.Pool g b q)]
    (hg : 0<g) (room : 2*b<q) {D:ℝ} (hd : 0≤D)
    (h : ∀ ζ : ℂ, ζ^(g*q)=1 → ζ^q ≠ 1 → ‖ζ‖=1 →
      ‖∑ v : Balance.Pool g b q, ζ^(weight v.val)‖ ≤ D) :
    |(localCount g b q:ℝ) - (Balance.freeCount g b q:ℝ)/g| ≤ D := by
  classical
  have hq : 0<q := by omega
  have hn := (Nat.mul_pos hg hq).ne'
  let z := Complex.exp (2 * Real.pi * Complex.I / ↑(g*q))
  have hz : IsPrimitiveRoot z (g*q) := Complex.isPrimitiveRoot_exp (g*q) hn
  let F (j : ℕ) := ∑ v : Pool g b q, (z^j)^weight v.val
  have total : ∑ j ∈ range g, F j = (g:ℂ)*localCount g b q := by
    unfold F
    rw [sum_comm,local_card g (by omega : b<q),Nat.card_eq_fintype_card,Fintype.card_subtype]
    simp_rw [filter_weight hz (quotient_dvd _)]
    rw [← sum_filter,sum_const,nsmul_eq_mul,mul_comm]
  have zero : F 0 = (freeCount g b q:ℂ) := by
    simp [F,freeCount,Nat.card_eq_fintype_card]
  have one (j : ℕ) (hj : j ∈ (range g).erase 0) : ‖F j‖ ≤ D := by
    obtain ⟨hj0,hjg⟩ := mem_erase.mp hj
    have hjg' := mem_range.mp hjg
    have eq : (z^j)^(g*q)=1 := by rw [← pow_mul,mul_comm,pow_mul,hz.pow_eq_one,one_pow]
    apply h (z^j) eq _ (Complex.norm_eq_one_of_pow_eq_one eq hn)
    rw [← pow_mul,ne_eq,hz.pow_eq_one_iff_dvd]
    intro hdiv
    have hle := Nat.le_of_dvd (Nat.mul_pos (Nat.pos_of_ne_zero hj0) hq) hdiv
    exact (Nat.not_le_of_gt (Nat.mul_lt_mul_of_pos_right hjg' hq)) hle
  have hu : ‖∑ j ∈ (range g).erase 0, F j‖ ≤ (g:ℝ)*D := by
    apply (norm_sum_le _ _).trans
    apply (sum_le_card_nsmul _ _ _ one).trans
    rw [nsmul_eq_mul]
    apply mul_le_mul_of_nonneg_right _ hd
    exact_mod_cast (card_erase_le (s:=range g) (a:=0)).trans_eq (card_range g)
  rw [sum_erase_eq_sub (mem_range.mpr hg),total,zero] at hu
  have hu' : |(g:ℝ)*(localCount g b q:ℝ) - (freeCount g b q:ℝ)| ≤ g*D := by
    simpa only [Complex.norm_real,Real.norm_eq_abs] using (show ‖(((g:ℝ)*(localCount g b q:ℝ) - (freeCount g b q:ℝ):ℝ):ℂ)‖ ≤ g*D by
      push_cast
      exact hu)
  have gp : (0:ℝ)<g := by exact_mod_cast hg
  apply le_of_mul_le_mul_left _ gp
  rw [← abs_of_pos gp,← abs_mul,abs_of_pos gp,mul_sub,mul_div_cancel₀ _ gp.ne']
  exact hu'

end
end A002956.ColorSieve
