import A002956.DefectSign
import A002956.ParityStep

/-! # The exact degree of the first omitted term at an individual input -/
namespace A002956.Power
open Finset Filter Asymptotics
noncomputable section

/-- The partition and elementary truncations share the Newton rows. -/
def newtonProfile (b : Bool) : DivisorProfile where
  U := signedApprox b
  D := signedProfile b
  active := signedActive b
  zero_iff := signedProfile_zero_iff b
  eq_iff := signedProfile_eq_iff b
  diagonal K := ⟨by omega,Or.inl (by simpa using signed_const_ne (show 0<K+2 by omega))⟩
  recurring K := by
    obtain ⟨j,hj,hc⟩ := Cubic.first_row_infinite (K/2+1)
    refine ⟨2*j-1,by omega,signedProfile_ne_of_odd (Nat.odd_iff.mpr (by omega)) ?_ b 1⟩
    rwa [show (2*j-1+1)/2=j by omega]
  skip := signedApprox_eq_of_zero
  leading := signed_relative b

/-- Preserve the two original choices of truncation at every call site. -/
instance : Coe Bool DivisorProfile := ⟨newtonProfile⟩

private theorem nonzero_monotone {b : DivisorProfile} {j m n : ℕ} (hd : m ∣ n)
    (h : b.D j m ≠ 0) : b.D j n ≠ 0 :=
  fun hz => h ((b.zero_iff j m).mpr fun g hg ha hgm =>
    (b.zero_iff j n).mp hz g hg ha (hgm.trans hd))

private theorem active_exists (b : DivisorProfile) (K n : ℕ) :
    ∃ j, K ≤ j ∧ b.D j n ≠ 0 := by
  obtain ⟨j,hj,hc⟩ := b.recurring K
  exact ⟨j,hj,nonzero_monotone (one_dvd n) hc⟩

open scoped Classical in
/-- The first order at which a divisor of this input is active. -/
def firstActive (b : DivisorProfile) (K n : ℕ) : ℕ :=
  Nat.find (active_exists b K n)

variable (b : DivisorProfile) (K n : ℕ)

theorem firstActive_spec :
    let J := firstActive b K n
    K ≤ J ∧ b.D J n ≠ 0 ∧ ∀ j, K ≤ j → j < J → b.D j n = 0 := by
  classical
  have hs := Nat.find_spec (active_exists b K n)
  exact ⟨hs.1,hs.2,fun j hj hu => Classical.byContradiction fun h =>
    Nat.find_min (active_exists b K n) hu ⟨hj,h⟩⟩

theorem firstActive_le {j : ℕ} (hk : K ≤ j) (hj : b.D j n ≠ 0) :
    firstActive b K n ≤ j :=
  le_of_not_gt fun h => hj ((firstActive_spec b K n).2.2 j hk h)

theorem firstActive_antitone {m n : ℕ} (hd : m ∣ n) :
    firstActive b K n ≤ firstActive b K m :=
  firstActive_le b K n (firstActive_spec b K m).1
    (nonzero_monotone hd (firstActive_spec b K m).2.1)

theorem active_dvd :
    let J := firstActive b K n
    ∃ g ∈ Icc 1 (J+2), b.active J g ∧ g ∣ n := by
  have h := (firstActive_spec b K n).2.1
  rw [ne_eq,b.zero_iff] at h
  push_neg at h
  exact h

def activeProfile (b : DivisorProfile) (K n : ℕ) := b.D (firstActive b K n) n

/-- Every skipped increment vanishes, including at small inputs. -/
theorem firstActive_skip {j : ℕ} (hj : K ≤ j) (hu : j ≤ firstActive b K n) :
    b.U K n = b.U j n := by
  induction j,hj using Nat.le_induction with
  | base => rfl
  | succ j hj ih =>
    exact (ih (by omega)).trans (b.skip ((firstActive_spec b K n).2.2 j hj hu))

theorem firstActive_eq :
    b.U K n = b.U (firstActive b K n) n :=
  firstActive_skip b K n (firstActive_spec b K n).1 le_rfl

/-- The maximum occurs at 1 and is the same for both formulas. -/
theorem firstActive_one (b : Bool) (K : ℕ) :
    IsLeast {j | K ≤ j ∧ Odd j ∧ Deep.coeff 1 ((j+1)/2) ≠ 0} (firstActive b K 1) := by
  obtain ⟨hk,hne,_⟩ := firstActive_spec b K 1
  refine ⟨⟨hk,(signedProfile_nowhere_zero_iff b _).mp
    (fun i => nonzero_monotone (b:=newtonProfile b) (one_dvd i) hne)⟩,?_⟩
  exact fun j hj => firstActive_le b K 1 hj.1 (signedProfile_ne_of_odd hj.2.1 hj.2.2 b 1)

end
end A002956.Power
