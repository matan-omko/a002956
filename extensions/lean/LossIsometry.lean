import StateInterval

/-! # The intervals and the loss of every bounded decoder determine each other

A prediction of size twice a common bound, concentrated at a single
state, reads one endpoint directly from the global loss. This proves a
converse to stability with exactly the same constant.
-/
namespace Joint
noncomputable section

variable {α : Type*} {W : ℕ → α} {N : ℕ} {z f : ℕ → ℝ} {d : α → ℝ}
  {A B δ r : ℝ} {y : α}

/-- Only the tail of realized readings matters. -/
def BoundedDecoder (W : ℕ → α) (N : ℕ) (d : α → ℝ) : Prop :=
  ∃ A : ℝ, ∀ n, N ≤ n → |d (W n)| ≤ A

def decoderLoss (W : ℕ → α) (z : ℕ → ℝ) (N : ℕ) (d : α → ℝ) : ℝ :=
  sSup {r | ∃ n, N ≤ n ∧ |z n - d (W n)| = r}

def stateDiscrepancy (W : ℕ → α) (z f : ℕ → ℝ) (N : ℕ) : ℝ :=
  sSup {r | ∃ y, Realized W N y ∧
    max |stateLo W z N y - stateLo W f N y| |stateHi W z N y - stateHi W f N y| = r}

theorem boundedDecoder_of_finite (hw : (Set.range W).Finite) (N : ℕ) (d : α → ℝ) :
    BoundedDecoder W N d := by
  obtain ⟨B,hB⟩ := (hw.image (fun y => |d y|)).bddAbove
  exact ⟨B,fun n _ => hB ⟨_,Set.mem_range_self n,rfl⟩⟩

theorem decoderLoss_le_iff (hz : ∀ n, N ≤ n → |z n| ≤ B) (hd : BoundedDecoder W N d) :
    decoderLoss W z N d ≤ r ↔ ∀ n, N ≤ n → |z n - d (W n)| ≤ r := by
  obtain ⟨D,hD⟩ := hd
  have hb : BddAbove {v | ∃ n, N ≤ n ∧ |z n - d (W n)| = v} := by
    refine ⟨B + D, ?_⟩
    rintro _ ⟨n,hn,rfl⟩
    exact (abs_sub _ _).trans (add_le_add (hz n hn) (hD n hn))
  rw [decoderLoss,csSup_le_iff hb ⟨_,N,le_rfl,rfl⟩]
  exact ⟨fun h n hn => h _ ⟨n,hn,rfl⟩,by rintro h _ ⟨n,hn,rfl⟩; exact h n hn⟩

/-- The unadjusted error is evaluation at the zero decoder. -/
theorem decoderLoss_zero (W : ℕ → α) (z : ℕ → ℝ) (N : ℕ) :
    decoderLoss W z N (fun _ => 0) = sSup {v | ∃ n, N ≤ n ∧ |z n| = v} := by
  simp only [decoderLoss,sub_zero]

/-- The whole loss function is the supremum of the statewise losses. -/
theorem decoderLoss_eq_states (hz : ∀ n, N ≤ n → |z n| ≤ B) (hd : BoundedDecoder W N d) :
    decoderLoss W z N d =
      sSup {v | ∃ y, Realized W N y ∧
        stateRad W z N y + |stateMid W z N y - d y| = v} := by
  have key (r : ℝ) := (decoderLoss_le_iff (r:=r) hz hd).trans (decoder_bound_iff W hz d r)
  have hb : ∀ v ∈ {v | ∃ y, Realized W N y ∧
      stateRad W z N y + |stateMid W z N y - d y| = v}, v ≤ decoderLoss W z N d := by
    rintro _ ⟨y,hy,rfl⟩
    exact (key _).mp le_rfl _ hy
  exact le_antisymm ((key _).mpr (fun y hy => le_csSup ⟨_,hb⟩ ⟨y,hy,rfl⟩))
    (csSup_le ⟨_,W N,⟨N,le_rfl,rfl⟩,rfl⟩ hb)

/-- Minimizing the same loss over bounded decoders gives the radius. -/
theorem decoderLoss_min (W : ℕ → α) (hz : ∀ n, N ≤ n → |z n| ≤ B) :
    IsLeast {r | ∃ d, BoundedDecoder W N d ∧ decoderLoss W z N d = r} (radius W z N) := by
  have h := minimax (W:=W) hz
  have hl (d : α → ℝ) (hd : BoundedDecoder W N d) : radius W z N ≤ decoderLoss W z N d :=
    h.2 ⟨d,(decoderLoss_le_iff hz hd).mp le_rfl⟩
  obtain ⟨g,hg⟩ := h.1
  have hb : BoundedDecoder W N g := by
    refine ⟨radius W z N + B,fun n hn => ?_⟩
    have ht := abs_sub_le (g (W n)) (z n) 0
    rw [sub_zero,sub_zero,abs_sub_comm] at ht
    exact ht.trans (add_le_add (hg n hn) (hz n hn))
  refine ⟨⟨g,hb,le_antisymm ((decoderLoss_le_iff hz hb).mpr hg) (hl g hb)⟩,?_⟩
  rintro _ ⟨d,hd,rfl⟩
  exact hl d hd

open Classical in
def probe (y : α) (t : ℝ) (u : α) : ℝ := if u = y then t else 0

theorem probe_bounded (W : ℕ → α) (N : ℕ) (y : α) (t : ℝ) :
    BoundedDecoder W N (probe y t) := by
  refine ⟨|t|,fun n _ => ?_⟩
  rw [probe]
  split <;> simp

private theorem probe_max (hz : ∀ n, N ≤ n → |z n| ≤ B)
    (hy : Realized W N y) {t : ℝ} (ht : |t| = 2*B) :
    decoderLoss W z N (probe y t) = max (t - stateLo W z N y) (stateHi W z N y - t) := by
  let r := max (t - stateLo W z N y) (stateHi W z N y - t)
  have h₁ : t - stateLo W z N y ≤ r := le_max_left _ _
  have h₂ : stateHi W z N y - t ≤ r := le_max_right _ _
  have hg := (state_bounds_iff hz hy t r).mpr ⟨by linarith, by linarith⟩
  have hr : B ≤ r := by
    obtain ⟨j,hj,hw⟩ := hy
    have htri := abs_sub_le t (z j) 0
    rw [sub_zero,sub_zero,abs_sub_comm t] at htri
    linarith [hz j hj,hg j hj hw]
  have hp := probe_bounded W N y t
  apply le_antisymm
  · apply (decoderLoss_le_iff hz hp).mpr
    intro n hn
    by_cases he : W n = y
    · rw [probe,if_pos he]
      exact hg n hn he
    · rw [probe,if_neg he,sub_zero]
      exact (hz n hn).trans hr
  · have h := (decoderLoss_le_iff hz hp).mp le_rfl
    have hh := (state_bounds_iff hz hy t (decoderLoss W z N (probe y t))).mp (by
      intro n hn he
      have hu := h n hn
      rw [probe,if_pos he] at hu
      exact hu)
    exact max_le (by linarith [hh.1]) (by linarith [hh.2])

/-- Two decoders supported at one state recover both of its endpoints. -/
theorem probe_losses (hz : ∀ n, N ≤ n → |z n| ≤ B) (hy : Realized W N y) :
    decoderLoss W z N (probe y (2*B)) = 2*B - stateLo W z N y ∧
    decoderLoss W z N (probe y (-(2*B))) = 2*B + stateHi W z N y := by
  have hB := (abs_nonneg _).trans (hz N le_rfl)
  have hlo := (state_bounds_iff hz hy 0 B).mp (fun n hn _ => by simpa using hz n hn)
  have hle := stateLo_le_stateHi hz hy
  constructor
  · rw [probe_max hz hy (abs_of_nonneg (by linarith : 0 ≤ 2*B)),max_eq_left]
    linarith [hlo.2]
  · have hn : |-(2*B)| = 2*B := by rw [abs_neg,abs_of_nonneg (by linarith)]
    rw [probe_max hz hy hn, max_eq_right] <;> linarith [hlo.1]

private theorem loss_transfer (hz : ∀ n, N ≤ n → |z n| ≤ B) (hf : ∀ n, N ≤ n → |f n| ≤ A)
    (he : ∀ y, Realized W N y → |stateLo W z N y - stateLo W f N y| ≤ δ ∧
      |stateHi W z N y - stateHi W f N y| ≤ δ) (hd : BoundedDecoder W N d) :
    decoderLoss W z N d ≤ decoderLoss W f N d + δ := by
  apply (decoderLoss_le_iff hz hd).mpr
  intro n hn
  have hy : Realized W N (W n) := ⟨n,hn,rfl⟩
  have hg := (state_bounds_iff hf hy (d (W n)) (decoderLoss W f N d)).mp (by
    intro j hj hw
    rw [← hw]
    exact (decoderLoss_le_iff hf hd).mp le_rfl j hj)
  have h := he _ hy
  apply (state_bounds_iff hz hy (d (W n)) _).mpr _ n hn rfl
  exact ⟨by linarith [hg.1,(abs_le.mp h.1).1],by linarith [hg.2,(abs_le.mp h.2).2]⟩

/-- Bound all losses exactly when both endpoints obey the same bound. -/
theorem loss_iff_endpoints (W : ℕ → α)
    (hz : ∀ n, N ≤ n → |z n| ≤ B) (hf : ∀ n, N ≤ n → |f n| ≤ A) :
    (∀ d, BoundedDecoder W N d → |decoderLoss W z N d - decoderLoss W f N d| ≤ δ) ↔
      ∀ y, Realized W N y → |stateLo W z N y - stateLo W f N y| ≤ δ ∧
        |stateHi W z N y - stateHi W f N y| ≤ δ := by
  constructor
  · intro h y hy
    let M := max B A
    have h₁ := probe_losses (B:=M) (z:=z) (fun n hn => (hz n hn).trans (le_max_left _ _)) hy
    have h₂ := probe_losses (B:=M) (z:=f) (fun n hn => (hf n hn).trans (le_max_right _ _)) hy
    constructor
    · have h' := h _ (probe_bounded W N y (2*M))
      rw [h₁.1,h₂.1,sub_sub_sub_cancel_left,abs_sub_comm] at h'
      exact h'
    · have h' := h _ (probe_bounded W N y (-(2*M)))
      rw [h₁.2,h₂.2,add_sub_add_left_eq_sub] at h'
      exact h'
  · intro h d hd
    have h' : ∀ y, Realized W N y → |stateLo W f N y - stateLo W z N y| ≤ δ ∧
        |stateHi W f N y - stateHi W z N y| ≤ δ := by
      intro y hy
      rw [abs_sub_comm,abs_sub_comm (stateHi W f N y)]
      exact h y hy
    exact abs_sub_le_iff.mpr ⟨by linarith [loss_transfer hz hf h hd],
      by linarith [loss_transfer hf hz h' hd]⟩

theorem stateDiscrepancy_le_iff (W : ℕ → α)
    (hz : ∀ n, N ≤ n → |z n| ≤ B) (hf : ∀ n, N ≤ n → |f n| ≤ A) :
    stateDiscrepancy W z f N ≤ δ ↔
      ∀ y, Realized W N y → |stateLo W z N y - stateLo W f N y| ≤ δ ∧
        |stateHi W z N y - stateHi W f N y| ≤ δ := by
  have hb : BddAbove {r | ∃ y, Realized W N y ∧
      max |stateLo W z N y - stateLo W f N y| |stateHi W z N y - stateHi W f N y| = r} := by
    refine ⟨B+A,?_⟩
    rintro _ ⟨y,hy,rfl⟩
    exact max_le_iff.mpr (endpoints_perturb hz hy (f:=f) (fun n hn =>
      (abs_sub _ _).trans (add_le_add (hz n hn) (hf n hn))))
  rw [stateDiscrepancy,csSup_le_iff hb ⟨_,W N,⟨N,le_rfl,rfl⟩,rfl⟩]
  constructor
  · intro h y hy
    exact max_le_iff.mp (h _ ⟨y,hy,rfl⟩)
  · rintro h _ ⟨y,hy,rfl⟩
    exact max_le_iff.mpr (h y hy)

/-- The map from conditional intervals to the entire global loss function is isometric. -/
theorem loss_isometry (W : ℕ → α)
    (hz : ∀ n, N ≤ n → |z n| ≤ B) (hf : ∀ n, N ≤ n → |f n| ≤ A) :
    sSup {r | ∃ d, BoundedDecoder W N d ∧ |decoderLoss W z N d - decoderLoss W f N d| = r} =
       stateDiscrepancy W z f N := by
  have h (δ : ℝ) := (loss_iff_endpoints (δ:=δ) W hz hf).trans
    (stateDiscrepancy_le_iff W hz hf).symm
  have hb : ∀ r ∈ {r | ∃ d, BoundedDecoder W N d ∧
      |decoderLoss W z N d - decoderLoss W f N d| = r}, r ≤ stateDiscrepancy W z f N := by
    rintro _ ⟨d,hd,rfl⟩
    exact (h _).mpr le_rfl d hd
  have hz0 : BoundedDecoder W N (fun _ => 0) := ⟨0,fun _ _ => by simp⟩
  exact le_antisymm (csSup_le ⟨_,_,hz0,rfl⟩ hb)
    ((h _).mp (fun d hd => le_csSup ⟨_,hb⟩ ⟨d,hd,rfl⟩))

/-- The same discrepancy controls the optimum, even for different optimal decoders. -/
theorem radius_sub_le_discrepancy (W : ℕ → α)
    (hz : ∀ n, N ≤ n → |z n| ≤ B) (hf : ∀ n, N ≤ n → |f n| ≤ A) :
    |radius W z N - radius W f N| ≤ stateDiscrepancy W z f N := by
  have h := (loss_iff_endpoints W hz hf).mpr ((stateDiscrepancy_le_iff W hz hf).mp le_rfl)
  have h₁ := decoderLoss_min W hz
  have h₂ := decoderLoss_min W hf
  obtain ⟨d,hd,ed⟩ := h₁.1
  obtain ⟨g,hg,eg⟩ := h₂.1
  apply abs_sub_le_iff.mpr
  constructor
  · have hl : radius W z N ≤ decoderLoss W z N g := h₁.2 ⟨g,hg,rfl⟩
    linarith [(abs_sub_le_iff.mp (h g hg)).1]
  · have hl : radius W f N ≤ decoderLoss W f N d := h₂.2 ⟨d,hd,rfl⟩
    linarith [(abs_sub_le_iff.mp (h d hd)).2]

end
end Joint
