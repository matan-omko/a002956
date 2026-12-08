import EvenLeading
import EvenCanonical
import EvenRounded

/-! # Sharp asymptotics at every fixed order -/

namespace A002956.EvenStep
open Power Asymptotics Filter
noncomputable section

/-- The partition and elementary formulas have the same sharp pointwise
relative error whenever each row uses its own positive even spacing. -/
theorem sharp {h : ℕ → ℕ} (hh : ∀ g : ℕ, 0 < g → 0 < h g)
    (he : ∀ g : ℕ, 0 < g → Even (h g)) (b : Bool) (K : ℕ) :
    relError (approx h b K) =Θ[atTop] (fun n => x n ^ order K n) :=
  profile_theta he b K (profile_law hh b K) (profile_law hh b (K+1))

/-- One parity law for the three explicit formulas, with identical information
in each of their leading error profiles. The canonical coefficients are
independent of both the cutoff and the spacing. -/
theorem all_three :
    ∃ a : ℕ → ℕ → ℝ, Local a ∧
    ∀ K : ℕ, (relError (fun n => Leading.main n * Power.trunc (C a) K n)
        =Θ[atTop] (fun n => x n ^ order K n)) ∧
      ∀ h : ℕ → ℕ, (∀ g : ℕ, 0 < g → 0 < h g) →
        (∀ g : ℕ, 0 < g → Even (h g)) → ∀ b : Bool,
        (relError (approx h b K) =Θ[atTop] (fun n => x n ^ order K n)) ∧
        (∀ n m, C a (K+1) n = C a (K+1) m ↔ profile h b K n = profile h b K m) := by
  obtain ⟨a,ha⟩ := exists_local
  exact ⟨a,ha,fun K => ⟨canonical_theta ha K,fun h hh he b =>
    ⟨sharp hh he b K,same_information ha he b K⟩⟩⟩

/-- A single spacing in every row. -/
theorem constant_sharp {h : ℕ} (hh : 0 < h) (he : Even h) (b : Bool) (K : ℕ) :
    relError (approx (fun _ => h) b K) =Θ[atTop] (fun n => x n ^ order K n) :=
  sharp (fun _ _ => hh) (fun _ _ => he) b K

/-- Round the common mass step K+1 up to an even spacing in each row.
When extracting the first nonzero term both profiles use this same vector. -/
theorem rounded_sharp (b : Bool) (K : ℕ) :
    relError (approx (rounded (K+1)) b K) =Θ[atTop] (fun n => x n ^ order K n) :=
  sharp (fun _ hg => rounded_pos (Nat.succ_pos K) hg) (fun g _ => rounded_even _ g) b K

theorem rounded_information {a : ℕ → ℕ → ℝ} (ha : Local a) (b : Bool) (K n m : ℕ) :
    C a (K+1) n = C a (K+1) m ↔
      profile (rounded (K+1)) b K n = profile (rounded (K+1)) b K m :=
  same_information ha (fun g _ => rounded_even _ g) b K n m

end
end A002956.EvenStep
