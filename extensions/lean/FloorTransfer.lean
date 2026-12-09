import Fibers
import FiberTransfer

/-! # The recurrent floor of any tail problem -/
namespace Joint
open Filter
open scoped Topology
variable {α : Type*} {W : ℕ → α} {c : ℕ → ℝ}

/-- Restricting to a tail preserves every within-fiber difference of recurrent data. -/
theorem radius_of_returns (h : Returns W c) (N : ℕ) :
    radius W c N = FiberMinimax.radius W c := by
  have he : FiberMinimax.gaps (fun n : {i : ℕ // N ≤ i} => W n.val) (fun n => c n.val)
      = FiberMinimax.gaps W c := by
    ext t
    constructor
    · rintro ⟨n,m,hw,rfl⟩
      exact ⟨n.val,m.val,hw,rfl⟩
    · rintro ⟨n,m,hw,rfl⟩
      obtain ⟨i,hi,hi',hic⟩ := h n N
      obtain ⟨j,hj,hj',hjc⟩ := h m N
      exact ⟨⟨i,hi⟩,⟨j,hj⟩,hi'.symm.trans (hw.trans hj'),
        show |c i - c j| = |c n - c m| by rw [hic,hjc]⟩
  rw [radius,FiberMinimax.radius,he,FiberMinimax.radius]

theorem periodic_bound {q : ℕ} (hq : 0 < q) (hp : Function.Periodic c q) :
    ∃ B : ℝ, ∀ n, |c n| ≤ B := by
  obtain ⟨B,hB⟩ := ((Set.finite_Iio q).image (fun n => |c n|)).bddAbove
  refine ⟨B,fun n => hB ⟨n % q,Nat.mod_lt _ hq,?_⟩⟩
  have h := hp.nat_mul (n / q) (n % q)
  rw [Nat.cast_id,Nat.mod_add_div'] at h
  exact congrArg _ h.symm

end Joint
