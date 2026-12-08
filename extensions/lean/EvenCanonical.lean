import EvenParity

/-! # The canonical polynomial and the two even-step formulas

All three first omitted terms carry exactly the same arithmetic information.
They therefore have the same vanishing set, and their relative errors obey
the same parity law. -/
namespace A002956.EvenStep
open Power Finset Filter Asymptotics Power.Specialize
noncomputable section
variable {a : ℕ → ℕ → ℝ}

/-- At a common cutoff, equality of the first omitted coefficients gives
the same partition of the inputs for all three approximations. -/
theorem same_information (ha : Local a) {h : ℕ → ℕ} (he : ∀ g : ℕ, 0 < g → Even (h g)) (b : Bool) (K n m : ℕ) :
    C a (K+1) n = C a (K+1) m ↔ profile h b K n = profile h b K m :=
  (ha.individual_eq_iff (K+1) n m).trans (profile_eq_iff he b K n m).symm

theorem canonical_zero_iff (ha : Local a) (K n : ℕ) :
    C a (K+1) n = 0 ↔ Even K ∧ Odd n := by
  rw [← profile_zero_iff (h:=fun _ => 2) (fun _ _ => (by decide : Even (2:ℕ))) false K n,
      C, ha.individual_independent _ (fun g => w g n) (fun g => w_alg g n),
      profile, profile_independent (h:=fun _ => 2) (fun _ _ => (by decide : Even (2:ℕ))) false K
        (fun g => w g n) (fun g => w_alg g n)]

theorem canonical_theta (ha : Local a) (K : ℕ) :
    relError (fun n => Leading.main n * Power.trunc (C a) K n)
      =Θ[atTop] (fun n => x n ^ order K n) := by
  let U (k n : ℕ) := Leading.main n * Power.trunc (C a) k n
  have h (k : ℕ) :
      (fun n => normalized n - U k n / Leading.main n - C a (k+1) n * x n^(k+1))
      =O[atTop] (fun n => x n^(k+2)) := by
    apply (ha.good (k+1)).congr' _ (Eventually.of_forall fun _ => rfl)
    filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    have ht : 0 < (n.totient:ℝ) := by exact_mod_cast Nat.totient_pos.mpr hn
    have hp : 0 < Leading.main n := by unfold Leading.main; positivity
    unfold U
    rw [mul_div_cancel_left₀ _ hp.ne',
      Power.trunc, sum_range_succ, ←sub_sub]
    rfl
  refine common_theta U (fun k => C a (k+1)) K (h K) (h (K+1))
    (fun k => C_periodic a (k+1)) (canonical_zero_iff ha) ?_
  intro n hk hn
  have hz := (canonical_zero_iff ha K n).mpr ⟨hk,hn⟩
  simp only [U,Power.trunc,sum_range_succ _ (K+1),hz,zero_mul,add_zero]

end
end A002956.EvenStep
