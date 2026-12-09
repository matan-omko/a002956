import Schedule
import Mathlib.Order.Filter.AtTopBot.Basic

/-! Inverting the exact cost enumerates the first unresolved degrees. -/
namespace A002956.Joint
open Minimax.Design Filter

noncomputable def degree (b : ℕ) : ℕ :=
  Classical.choose (exists_crossing b) - 1

theorem degree_spec (b : ℕ) : cost (degree b) = b ∧ b < cost (degree b + 1) := by
  have h := Classical.choose_spec (exists_crossing b)
  unfold degree
  rw [Nat.sub_add_cancel h.1]
  exact ⟨(crossing_iff.mp h).2,h.2.2⟩

theorem degree_threshold (b : ℕ) : Threshold (degree b + 1) :=
  (crossing_iff.mp ⟨Nat.succ_pos _,(degree_spec b).1.le,(degree_spec b).2⟩).1

theorem degree_pos (b : ℕ) : 0 < degree b :=
  Nat.lt_of_succ_lt_succ (degree_threshold b).one_lt

theorem degree_unique {b s : ℕ} (h : cost s ≤ b) (h' : b < cost (s+1)) :
    s = degree b := by
  exact Nat.succ.inj (crossing_unique (m := s+1) (n := degree b+1)
    ⟨Nat.succ_pos _,h,h'⟩ ⟨Nat.succ_pos _,(degree_spec b).1.le,(degree_spec b).2⟩)

theorem le_degree_iff {s b : ℕ} : s ≤ degree b ↔ cost s ≤ b := by
  constructor
  · exact fun h => (cost_mono h).trans (degree_spec b).1.le
  · intro h
    exact le_of_not_gt fun h' => not_le.mpr (degree_spec b).2 ((cost_mono h').trans h)

theorem degree_strictMono : StrictMono degree := by
  intro a b hab
  exact lt_of_not_ge fun h => not_le.mpr hab ((degree_spec b).1.ge.trans
    (le_degree_iff.mp h))

theorem degree_top : Tendsto degree atTop atTop :=
  tendsto_atTop.2 fun s => (eventually_ge_atTop (cost s)).mono fun _ hb =>
    le_degree_iff.mpr hb

end A002956.Joint
