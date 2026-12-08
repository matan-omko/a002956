import Anchor
import A002956.DeepPointed
import A002956.Coefficient

/-! The zero-defect multiplicity is the number of pointed atoms.
The already established fixed-order counting bound therefore removes
the polylogarithmic loss in bounding its logarithm. -/
namespace A002956.Correction
open Real Finset DeepPointed
noncomputable section

theorem kernel_count_le {g : ℕ} (hg : 0 < g) :
    Nat.card {v : Counts g // ZeroFree v} ≤ a g * g := by
  let f (v : {v : Counts g // ZeroFree v}) : Records.Atom g × Fin g :=
    (⟨_,close_atom hg v.property⟩, closing hg v.val)
  have hi : Function.Injective f := by
    intro v w e
    have he : v.val + oneCopy (closing hg v.val) =
        w.val + oneCopy (closing hg w.val) := congrArg (fun p => p.1.val) e
    have hj : closing hg v.val = closing hg w.val := congrArg Prod.snd e
    rw [hj] at he
    exact Subtype.ext (add_right_cancel he)
  have h := Nat.card_le_card_of_injective f hi
  rw [Nat.card_prod,Nat.card_eq_fintype_card (α:= Fin g),Fintype.card_fin] at h
  exact h

theorem kernel_growth :
    ∃ C : ℝ, 0 < C ∧ ∀ g : ℕ, 0 < g →
      (Nat.card {v : Counts g // ZeroFree v} : ℝ) ≤ exp (C * √(g:ℝ)) := by
  obtain ⟨H,hH,hf⟩ := ArithmeticLaw.normalized_cap
  have hH' : 0 < H := zero_lt_one.trans_le hH
  refine ⟨H + π + 2, by positivity, fun g hg => ?_⟩
  have hp : 0 < (g:ℝ) := by positivity
  have hu : 1 ≤ √(g:ℝ) := one_le_sqrt.mpr (by exact_mod_cast hg)
  have ht : 0 < (g.totient:ℝ) := by exact_mod_cast Nat.totient_pos.mpr hg
  have hl : 0 < Leading.main g := by unfold Leading.main; positivity
  have h1 : (a g:ℝ) ≤ H * Leading.main g :=
    (div_le_iff₀ hl).mp ((le_abs_self _).trans (hf g))
  have h2 : Leading.main g ≤ exp (π * √(g:ℝ)) := by
    unfold Leading.main
    rw [div_le_iff₀ (by positivity),mul_comm (g.totient:ℝ)]
    have h3 : (g.totient:ℝ) ≤ 4 * √3 * g := by
      apply le_trans (b := (g:ℝ)) (by exact_mod_cast Nat.totient_le g)
      exact le_mul_of_one_le_left hp.le (by linarith [one_le_sqrt.mpr (by norm_num : (1:ℝ) ≤ 3)])
    exact mul_le_mul (exp_monotone (mul_le_mul_of_nonneg_left
      (sqrt_le_sqrt (by linarith : 2*(g:ℝ)/3 ≤ g)) pi_pos.le)) h3 ht.le (exp_pos _).le
  have h3 : H ≤ exp (H * √(g:ℝ)) :=
    (le_mul_of_one_le_right hH'.le hu).trans (by linarith [add_one_le_exp (H * √(g:ℝ))])
  have h4 : (g:ℝ) ≤ exp (2 * √(g:ℝ)) := by
    rw [two_mul,exp_add,← sq]
    exact (sq_sqrt hp.le).symm.le.trans (pow_le_pow_left₀ (sqrt_nonneg _)
      (by linarith [add_one_le_exp (√(g:ℝ))]) _)
  rw [add_mul,add_mul,exp_add,exp_add]
  apply le_trans (b := (a g:ℝ) * g) (by exact_mod_cast kernel_count_le hg)
  exact mul_le_mul (h1.trans (mul_le_mul h3 h2 hl.le (exp_pos _).le)) h4 hp.le (by positivity)

end
end A002956.Correction
