import A002956.FirstActive

/-! # Least period of the first nonzero degree together with its coefficient -/
namespace A002956.Power
open Finset
noncomputable section

variable (b : DivisorProfile) (K : ℕ)

open scoped Classical in
/-- Rows which can occur at the first nonzero order of some input. -/
def jointRows : Finset ℕ :=
  (Icc 1 (firstActive b K 1 + 2)).filter fun g =>
    g ≤ firstActive b K g + 2 ∧ b.active (firstActive b K g) g

theorem mem_jointRows {g : ℕ} :
    g ∈ jointRows b K ↔ g ∈ Icc 1 (firstActive b K g + 2) ∧
      b.active (firstActive b K g) g := by
  have := firstActive_antitone b K (one_dvd g)
  simp only [jointRows,mem_filter,mem_Icc]
  exact ⟨fun h => ⟨⟨h.1.1,h.2.1⟩,h.2.2⟩,fun h => ⟨⟨h.1.1,by omega⟩,h.1.2,h.2⟩⟩

/-- An active divisor at the first nonzero order is already active
at that same first order on its own diagonal. -/
theorem firstActive_of_dvd {j g n : ℕ} (hk : K ≤ j) (hj : j ≤ firstActive b K n)
    (hg : g ∈ Icc 1 (j+2)) (ha : b.active j g) (hd : g ∣ n) :
    firstActive b K g = j :=
  le_antisymm (firstActive_le b K g hk (fun hz =>
      (b.zero_iff j g).mp hz g hg ha dvd_rfl))
      (hj.trans (firstActive_antitone b K hd))

theorem jointRows_of_dvd {j g n : ℕ} (hk : K ≤ j) (hj : j ≤ firstActive b K n)
    (hg : g ∈ Icc 1 (j+2)) (ha : b.active j g) (hd : g ∣ n) :
    g ∈ jointRows b K := by
  rw [mem_jointRows,firstActive_of_dvd b K hk hj hg ha hd]
  exact ⟨hg,ha⟩

/-- Preserving the weights of these rows preserves the whole leading term. -/
theorem joint_of_weights {n m : ℕ} (h : ∀ g ∈ jointRows b K, w g n = w g m) :
    firstActive b K n = firstActive b K m ∧ activeProfile b K n = activeProfile b K m := by
  let j := min (firstActive b K n) (firstActive b K m)
  have h₁ := min_le_left (firstActive b K n) (firstActive b K m)
  have h₂ := min_le_right (firstActive b K n) (firstActive b K m)
  have hk : K ≤ j := le_min (firstActive_spec b K n).1 (firstActive_spec b K m).1
  have he : b.D j n = b.D j m := by
    apply (b.eq_iff j n m).mpr
    intro g hg ha
    by_cases hgn : g ∣ n
    · exact h g (jointRows_of_dvd b K hk h₁ hg ha hgn)
    by_cases hgm : g ∣ m
    · exact h g (jointRows_of_dvd b K hk h₂ hg ha hgm)
    rw [w_of_not_dvd hgn,w_of_not_dvd hgm]
  have hn : b.D j n ≠ 0 := by
    rcases min_choice (firstActive b K n) (firstActive b K m) with h'|h'
    · rw [show j = _ from h']; exact (firstActive_spec b K n).2.1
    · rw [he,show j = _ from h']; exact (firstActive_spec b K m).2.1
  have en := le_antisymm (firstActive_le b K n hk hn) h₁
  have em := le_antisymm (firstActive_le b K m hk (he ▸ hn)) h₂
  unfold activeProfile
  rw [en,em]
  exact ⟨rfl,he⟩

def jointPeriod := (jointRows b K).lcm fun g => g * rad g

theorem jointPeriod_pos : 0 < jointPeriod b K := by
  apply Nat.pos_of_ne_zero
  intro h
  obtain ⟨g,hg,he⟩ := Finset.lcm_eq_zero_iff.mp h
  exact (Nat.mul_pos (mem_Icc.mp ((mem_jointRows b K).mp hg).1).1 (rad_pos g)).ne' he

/-- Exact common periods of the leading degree and its signed coefficient. -/
theorem joint_periodic_iff (p : ℕ) :
    Function.Periodic (firstActive b K) p ∧ Function.Periodic (activeProfile b K) p ↔
      jointPeriod b K ∣ p := by
  rw [jointPeriod,Finset.lcm_dvd_iff]
  constructor
  · rintro ⟨hJ,hA⟩ g hg
    obtain ⟨hi,ha⟩ := (mem_jointRows b K).mp hg
    have hc (t : ℕ) : w g (p*t+g) = w g g := by
      rw [add_comm,mul_comm]
      have h := hA.nat_mul t g
      unfold activeProfile at h
      rw [hJ.nat_mul t g] at h
      exact (b.eq_iff _ _ _).mp h g hi ha
    have hw : Function.Periodic (fun t => w g (p*t+g)) 1 :=
      fun t => (hc (t+1)).trans (hc t).symm
    simpa using (w_affine_periodic_iff (mem_Icc.mp hi).1 p g 1).mp hw (Nat.gcd_dvd_left _ _)
  · intro h
    have he (n : ℕ) := joint_of_weights b K (n:=n+p) (m:=n) (fun g hg =>
      (w_periodic_iff (mem_Icc.mp ((mem_jointRows b K).mp hg).1).1).mpr (h g hg) n)
    exact ⟨fun n => (he n).1,fun n => (he n).2⟩

theorem firstActive_periodic :
    ∃ p : ℕ, 0 < p ∧ Function.Periodic (firstActive b K) p ∧
      Function.Periodic (activeProfile b K) p :=
  ⟨_,jointPeriod_pos b K,(joint_periodic_iff b K _).mpr dvd_rfl⟩

/-- A modulus determines both functions by gcd precisely when it is
a multiple of their least common period. -/
theorem joint_gcd_iff (M : ℕ) :
    (∀ n : ℕ, firstActive b K (n.gcd M) = firstActive b K n ∧
      activeProfile b K (n.gcd M) = activeProfile b K n) ↔ jointPeriod b K ∣ M := by
  constructor
  · intro h
    apply (joint_periodic_iff b K M).mp
    constructor
    · intro n; rw [←(h (n+M)).1,Nat.gcd_add_self_left,(h n).1]
    · intro n; rw [←(h (n+M)).2,Nat.gcd_add_self_left,(h n).2]
  · rw [jointPeriod,Finset.lcm_dvd_iff]
    exact fun h n => joint_of_weights b K fun g hg =>
      w_gcd (mem_Icc.mp ((mem_jointRows b K).mp hg).1).1 (h g hg) n

end
end A002956.Power
