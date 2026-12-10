import Fibers

/-! # Conditional intervals on an integer tail

No topology on the observations is required. Infima and suprema of the
response on a realized state determine the loss of every scalar prediction.
-/
namespace Joint
noncomputable section

variable {α : Type*} {W : ℕ → α} {y : α} {z f : ℕ → ℝ}
  {N n : ℕ} {a B δ : ℝ}

def Realized (W : ℕ → α) (N : ℕ) (y : α) : Prop :=
  ∃ n, N ≤ n ∧ W n = y

def stateValues (W : ℕ → α) (z : ℕ → ℝ) (N : ℕ) (y : α) : Set ℝ :=
  {v | ∃ n, N ≤ n ∧ W n = y ∧ z n = v}

def stateLo (W : ℕ → α) (z : ℕ → ℝ) (N : ℕ) (y : α) :=
  sInf (stateValues W z N y)

def stateHi (W : ℕ → α) (z : ℕ → ℝ) (N : ℕ) (y : α) :=
  sSup (stateValues W z N y)

def stateMid (W : ℕ → α) (z : ℕ → ℝ) (N : ℕ) (y : α) :=
  (stateLo W z N y + stateHi W z N y) / 2

def stateRad (W : ℕ → α) (z : ℕ → ℝ) (N : ℕ) (y : α) :=
  (stateHi W z N y - stateLo W z N y) / 2

theorem stateValues_nonempty (hy : Realized W N y) : (stateValues W z N y).Nonempty := by
  obtain ⟨n,hn,hw⟩ := hy
  exact ⟨z n,n,hn,hw,rfl⟩

theorem le_stateLo (hy : Realized W N y) (h : ∀ n, N ≤ n → W n = y → a ≤ z n) :
    a ≤ stateLo W z N y := by
  refine le_csInf (stateValues_nonempty hy) ?_
  rintro _ ⟨i,hi,hw,rfl⟩
  exact h i hi hw

theorem stateHi_le (hy : Realized W N y) (h : ∀ n, N ≤ n → W n = y → z n ≤ a) :
    stateHi W z N y ≤ a := by
  refine csSup_le (stateValues_nonempty hy) ?_
  rintro _ ⟨i,hi,hw,rfl⟩
  exact h i hi hw

theorem stateLo_le (hz : ∀ n, N ≤ n → |z n| ≤ B) (hn : N ≤ n) (hw : W n = y) :
    stateLo W z N y ≤ z n := by
  refine csInf_le ⟨-B,?_⟩ ⟨n,hn,hw,rfl⟩
  rintro _ ⟨i,hi,_,rfl⟩
  exact (abs_le.mp (hz i hi)).1

theorem le_stateHi (hz : ∀ n, N ≤ n → |z n| ≤ B) (hn : N ≤ n) (hw : W n = y) :
    z n ≤ stateHi W z N y := by
  refine le_csSup ⟨B,?_⟩ ⟨n,hn,hw,rfl⟩
  rintro _ ⟨i,hi,_,rfl⟩
  exact (abs_le.mp (hz i hi)).2

theorem stateLo_le_stateHi (hz : ∀ n, N ≤ n → |z n| ≤ B) (hy : Realized W N y) :
    stateLo W z N y ≤ stateHi W z N y := by
  obtain ⟨n,hn,hw⟩ := hy
  exact (stateLo_le hz hn hw).trans (le_stateHi hz hn hw)

theorem state_bounds_iff (hz : ∀ n, N ≤ n → |z n| ≤ B) (hy : Realized W N y)
    (d r : ℝ) : (∀ n, N ≤ n → W n = y → |z n - d| ≤ r) ↔
      d - r ≤ stateLo W z N y ∧ stateHi W z N y ≤ d + r := by
  constructor
  · intro h
    exact ⟨le_stateLo hy (fun n hn hw => by linarith [(abs_le.mp (h n hn hw)).1]),
      stateHi_le hy (fun n hn hw => by linarith [(abs_le.mp (h n hn hw)).2])⟩
  · rintro ⟨hl,hu⟩ n hn hw
    exact abs_le.mpr ⟨by linarith [stateLo_le hz hn hw],by linarith [le_stateHi hz hn hw]⟩

theorem state_loss_iff (hz : ∀ n, N ≤ n → |z n| ≤ B) (hy : Realized W N y)
    (d r : ℝ) : (∀ n, N ≤ n → W n = y → |z n - d| ≤ r) ↔
      stateRad W z N y + |stateMid W z N y - d| ≤ r := by
  rw [state_bounds_iff hz hy, stateRad, stateMid, add_comm (_ / 2) (|_ - d|),
    ← le_sub_iff_add_le, abs_le]
  constructor <;> rintro ⟨hl,hu⟩ <;> constructor <;> linarith

/-- Worst loss on a single state, allowing unattained extremal values. -/
theorem state_loss_eq (hz : ∀ n, N ≤ n → |z n| ≤ B) (hy : Realized W N y)
    (d : ℝ) : sSup {v | ∃ n, N ≤ n ∧ W n = y ∧ |z n - d| = v} =
      stateRad W z N y + |stateMid W z N y - d| := by
  have h := (state_loss_iff hz hy d _).mpr le_rfl
  have hu : ∀ v ∈ {v | ∃ n, N ≤ n ∧ W n = y ∧ |z n - d| = v},
      v ≤ stateRad W z N y + |stateMid W z N y - d| := by
    rintro _ ⟨i,hi,hw,rfl⟩
    exact h i hi hw
  apply le_antisymm
  · obtain ⟨i,hi,hw⟩ := hy
    exact csSup_le ⟨_,i,hi,hw,rfl⟩ hu
  · exact (state_loss_iff hz hy d _).mp (fun i hi hw =>
      le_csSup ⟨_,hu⟩ ⟨i,hi,hw,rfl⟩)

theorem decoder_bound_iff (W : ℕ → α) (hz : ∀ n, N ≤ n → |z n| ≤ B)
    (d : α → ℝ) (r : ℝ) :
    (∀ n, N ≤ n → |z n - d (W n)| ≤ r) ↔
      ∀ y, Realized W N y → stateRad W z N y + |stateMid W z N y - d y| ≤ r := by
  constructor
  · intro h y hy
    exact (state_loss_iff hz hy (d y) r).mp (fun n hn hw => by rw [← hw]; exact h n hn)
  · intro h n hn
    have hy : Realized W N (W n) := ⟨n,hn,rfl⟩
    exact (state_loss_iff hz hy _ r).mpr (h _ hy) n hn rfl

theorem fits_states_iff (W : ℕ → α) (hz : ∀ n, N ≤ n → |z n| ≤ B) (r : ℝ) :
    Fits W z N r ↔ ∀ y, Realized W N y → stateRad W z N y ≤ r := by
  constructor
  · rintro ⟨d,h⟩ y hy
    exact (le_add_of_nonneg_right (abs_nonneg _)).trans
      ((decoder_bound_iff W hz d r).mp h y hy)
  · intro h
    exact ⟨stateMid W z N,(decoder_bound_iff W hz _ r).mpr (fun y hy => by
      simpa only [sub_self,abs_zero,add_zero] using h y hy)⟩

theorem radius_eq_states (W : ℕ → α) (hz : ∀ n, N ≤ n → |z n| ≤ B) :
    radius W z N = sSup {r | ∃ y, Realized W N y ∧ stateRad W z N y = r} := by
  have hm := minimax (W:=W) hz
  have hu : ∀ r ∈ {r | ∃ y, Realized W N y ∧ stateRad W z N y = r}, r ≤ radius W z N := by
    rintro _ ⟨y,hy,rfl⟩
    exact (fits_states_iff W hz _).mp hm.1 y hy
  exact le_antisymm (hm.2 ((fits_states_iff W hz _).mpr
    fun y hy => le_csSup ⟨_,hu⟩ ⟨y,hy,rfl⟩))
    (csSup_le ⟨_,W N,⟨N,le_rfl,rfl⟩,rfl⟩ hu)

/-- Uniform closeness on a tail transfers boundedness on that same tail. -/
theorem bounded_of_close (hz : ∀ n, N ≤ n → |z n| ≤ B)
    (he : ∀ n, N ≤ n → |z n - f n| ≤ δ) :
    ∀ n, N ≤ n → |f n| ≤ δ + B := by
  intro n hn
  have h := abs_sub_le (f n) (z n) 0
  rw [abs_sub_comm (f n) (z n),sub_zero,sub_zero] at h
  exact h.trans (add_le_add (he n hn) (hz n hn))

/-- The two endpoints are simultaneously 1-Lipschitz for the uniform error. -/
theorem endpoints_perturb (hz : ∀ n, N ≤ n → |z n| ≤ B) (hy : Realized W N y)
    (he : ∀ n, N ≤ n → |z n - f n| ≤ δ) :
    |stateLo W z N y - stateLo W f N y| ≤ δ ∧
    |stateHi W z N y - stateHi W f N y| ≤ δ := by
  have hf := bounded_of_close hz he
  constructor <;> apply abs_sub_le_iff.mpr <;> constructor
  · rw [sub_le_comm]
    exact le_stateLo hy fun i hi hw => by linarith [stateLo_le hz hi hw,(abs_le.mp (he i hi)).2]
  · rw [sub_le_comm]
    exact le_stateLo hy fun i hi hw => by linarith [stateLo_le hf hi hw,(abs_le.mp (he i hi)).1]
  · rw [sub_le_iff_le_add]
    exact stateHi_le hy fun i hi hw => by linarith [le_stateHi hf hi hw,(abs_le.mp (he i hi)).2]
  · rw [sub_le_iff_le_add]
    exact stateHi_le hy fun i hi hw => by linarith [le_stateHi hz hi hw,(abs_le.mp (he i hi)).1]

end
end Joint
