import LossIsometry
import ListEndpoints

/-! # Conditional intervals and the loss of the list midpoint

Every loss is controlled by the two endpoint errors, and conversely.
In particular a midpoint pays the interval error only once. -/
namespace Joint
noncomputable section
open Metric

variable {α : Type*} {W : ℕ → α} {z f c lo hi : ℕ → ℝ}
  {N T : ℕ} {A B δ : ℝ} {y : α}

def stateInterval (W : ℕ → α) (z : ℕ → ℝ) (N : ℕ) (y : α) :=
  Set.Icc (stateLo W z N y) (stateHi W z N y)

theorem state_distance (hz : ∀ n, N ≤ n → |z n| ≤ B)
    (hf : ∀ n, N ≤ n → |f n| ≤ A) (hy : Realized W N y) :
    hausdorffDist (stateInterval W z N y) (stateInterval W f N y) =
      |stateMid W z N y - stateMid W f N y| + |stateRad W z N y - stateRad W f N y| :=
  (hausdorff_Icc (stateLo_le_stateHi hz hy) (stateLo_le_stateHi hf hy)).trans
    (endpoint_diamond _ _ _ _)

theorem interval_isometry (W : ℕ → α) (hz : ∀ n, N ≤ n → |z n| ≤ B)
    (hf : ∀ n, N ≤ n → |f n| ≤ A) :
    sSup {r | ∃ d, BoundedDecoder W N d ∧
      |decoderLoss W z N d - decoderLoss W f N d| = r} =
    sSup {r | ∃ y, Realized W N y ∧
      hausdorffDist (stateInterval W z N y) (stateInterval W f N y) = r} := by
  rw [loss_isometry W hz hf, stateDiscrepancy]
  congr 1
  ext r
  constructor <;> rintro ⟨y,hy,rfl⟩ <;> refine ⟨y,hy,?_⟩
  · exact hausdorff_Icc (stateLo_le_stateHi hz hy) (stateLo_le_stateHi hf hy)
  · exact (hausdorff_Icc (stateLo_le_stateHi hz hy) (stateLo_le_stateHi hf hy)).symm

theorem interval_transfer (W : ℕ → α) (hz : ∀ n, N ≤ n → |z n| ≤ B)
    (he : ∀ n, N ≤ n → |z n - f n| ≤ δ) :
    stateDiscrepancy W z f N ≤ δ ∧
    (∀ d, BoundedDecoder W N d → |decoderLoss W z N d - decoderLoss W f N d| ≤ δ) ∧
    ∀ y, Realized W N y →
      hausdorffDist (stateInterval W z N y) (stateInterval W f N y) ≤ δ := by
  have hf := bounded_of_close hz he
  have h := fun y (hy : Realized W N y) => endpoints_perturb hz hy he
  refine ⟨(stateDiscrepancy_le_iff W hz hf).mpr h, (loss_iff_endpoints W hz hf).mpr h, ?_⟩
  intro y hy
  rw [stateInterval, stateInterval, hausdorff_Icc (stateLo_le_stateHi hz hy)
    (stateLo_le_stateHi hf hy)]
  exact max_le (h y hy).1 (h y hy).2

/-- Any uniform interval tolerance is paid just once by the model midpoint. -/
theorem midpoint_of_intervals (W : ℕ → α) (hz : ∀ n, N ≤ n → |z n| ≤ A)
    (hf : ∀ n, N ≤ n → |f n| ≤ B)
    (hd : ∀ y, Realized W N y →
      hausdorffDist (stateInterval W z N y) (stateInterval W f N y) ≤ δ)
    (n : ℕ) (hn : N ≤ n) :
    |z n - stateMid W f N (W n)| ≤ radius W z N + δ := by
  have hy : Realized W N (W n) := ⟨n,hn,rfl⟩
  have hr := (fits_states_iff W hz _).mp (minimax (W:=W) hz).1 _ hy
  have hm := (state_distance hz hf hy).symm.trans_le (hd _ hy)
  exact (state_loss_iff hz hy _ _).mpr
    (add_le_add hr ((le_add_of_nonneg_right (abs_nonneg _)).trans hm)) n hn rfl

theorem midpoint_transfer (W : ℕ → α) (hz : ∀ n, N ≤ n → |z n| ≤ A)
    (hd : ∀ n, N ≤ n → |z n - f n| ≤ δ) (n : ℕ) (hn : N ≤ n) :
    |z n - stateMid W f N (W n)| ≤ radius W z N + δ :=
  midpoint_of_intervals W hz (bounded_of_close hz hd) (interval_transfer W hz hd).2.2 n hn

theorem midrange_transfer (hr : Returns W c) (hc : ∀ n, |c n| ≤ B)
    (he : ∀ n v r, (∀ j, W j = W n → |v - c j| ≤ 2*r) ↔
      v - lo n ≤ 2*r ∧ hi n - v ≤ 2*r)
    (hz : ∀ n, N ≤ n → |z n| ≤ A)
    (hd : ∀ n, N ≤ n → |z n - cap f c T n| ≤ δ) (n : ℕ) (hn : N ≤ n) :
    |z n - midrange W f lo hi N T (W n)| ≤ radius W z N + δ := by
  have h : ∃ j, W j = W n := ⟨n,rfl⟩
  obtain ⟨hl,hu⟩ := list_endpoints (N:=N) (T:=T) (f:=f) hr hc he h.choose
  rw [h.choose_spec] at hl hu
  rw [midrange, dif_pos h, ← hl, ← hu]
  exact midpoint_transfer W hz hd n hn

/-- At zero tolerance this recovers exact optimality for the finite model. -/
theorem midrange_optimal (hr : Returns W c) (hc : ∀ n, |c n| ≤ B)
    (he : ∀ n v r, (∀ j, W j = W n → |v - c j| ≤ 2*r) ↔
      v - lo n ≤ 2*r ∧ hi n - v ≤ 2*r) (n : ℕ) (hn : N ≤ n) :
    |cap f c T n - midrange W f lo hi N T (W n)| ≤ radius W (cap f c T) N := by
  obtain ⟨D,hD⟩ := cap_bounded f T hc
  simpa using midrange_transfer (f:=f) (T:=T) (δ:=0) hr hc he
    (fun i _ => hD i) (fun i _ => by simp) n hn

end
end Joint
