import Fibers

/-! # Exact finite reduction of a tail radius

A periodic pair of observations and reference values requires only one
complete period beyond the exceptional indices. The radius changes by
at most the uniform error made in replacing the values at those indices
and on the periodic tail.
-/
namespace Joint
noncomputable section

variable {α : Type*} {W : ℕ → α} {z f c : ℕ → ℝ}
  {N T p : ℕ} {B δ : ℝ}

/-- Values before the cutoff and a reference profile thereafter. -/
def cap (f c : ℕ → ℝ) (T n : ℕ) := if n < T then f n else c n

/-- Half the largest gap at equal observations in one finite interval. -/
def finiteRadius (W : ℕ → α) (f c : ℕ → ℝ) (N T p : ℕ) : ℝ :=
  FiberMinimax.radius (fun n : {i : ℕ // N ≤ i ∧ i < max N T + p} => W n.val)
    (fun n => cap f c T n.val)

/-- The map from bounded data to optimal error is 1-Lipschitz. -/
theorem radius_perturb (W : ℕ → α) (hz : ∀ n, N ≤ n → |z n| ≤ B)
    (he : ∀ n, N ≤ n → |z n - f n| ≤ δ) :
    |radius W z N - radius W f N| ≤ δ := by
  have hf : ∀ n, N ≤ n → |f n| ≤ δ + B := by
    intro n hn
    have h := (abs_sub_le (f n) (z n) 0)
    rw [abs_sub_comm (f n) (z n), sub_zero, sub_zero] at h
    exact h.trans (add_le_add (he n hn) (hz n hn))
  have hm := minimax (W := W) hz
  have hm' := minimax (W := W) hf
  obtain ⟨g,hg⟩ := hm.1
  obtain ⟨g',hg'⟩ := hm'.1
  have h₁ : radius W f N ≤ δ + radius W z N := by
    refine hm'.2 ⟨g,fun n hn => (abs_sub_le (f n) (z n) _).trans ?_⟩
    rw [abs_sub_comm (f n) (z n)]
    exact add_le_add (he n hn) (hg n hn)
  have h₂ : radius W z N ≤ δ + radius W f N :=
    hm.2 ⟨g',fun n hn => (abs_sub_le (z n) (f n) _).trans
      (add_le_add (he n hn) (hg' n hn))⟩
  exact abs_sub_le_iff.mpr ⟨by linarith,by linarith⟩

private theorem reduce_mod {v : ℕ → α} (hv : Function.Periodic v p)
    {k n : ℕ} (hk : k ≤ n) : v n = v (k + (n-k) % p) := by
  have e := hv.nat_mul ((n-k) / p) (k + (n-k) % p)
  rw [Nat.cast_id, Nat.add_assoc, Nat.mod_add_div', Nat.add_sub_of_le hk] at e
  exact e

private theorem representative (hp : 0 < p) (hw : Function.Periodic W p)
    (hc : Function.Periodic c p) {n : ℕ} (hn : N ≤ n) :
    ∃ i, (N ≤ i ∧ i < max N T + p) ∧ W n = W i ∧ cap f c T n = cap f c T i := by
  let k := max N T
  by_cases h : n < k
  · exact ⟨n,⟨hn,h.trans_le (Nat.le_add_right k p)⟩,rfl,rfl⟩
  have hk := le_of_not_gt h
  let i := k + (n-k) % p
  have hi : k ≤ i := Nat.le_add_right _ _
  have ht : T ≤ k := le_max_right _ _
  refine ⟨i,⟨(le_max_left N T).trans hi,
    Nat.add_lt_add_left (Nat.mod_lt (n-k) hp) k⟩,reduce_mod hw hk,?_⟩
  simpa only [cap,if_neg (not_lt.mpr (ht.trans hk)),if_neg (not_lt.mpr (ht.trans hi))]
    using reduce_mod hc hk

/-- Every gap occurs among the exceptional indices and one period of the tail. -/
theorem cap_radius_eq (hp : 0 < p) (hw : Function.Periodic W p)
    (hc : Function.Periodic c p) :
    radius W (cap f c T) N = finiteRadius W f c N T p := by
  have he : FiberMinimax.gaps (fun n : {i : ℕ // N ≤ i} => W n.val)
      (fun n => cap f c T n.val) =
      FiberMinimax.gaps (fun n : {i : ℕ // N ≤ i ∧ i < max N T + p} => W n.val)
      (fun n => cap f c T n.val) := by
    ext t
    constructor
    · rintro ⟨n,m,h,rfl⟩
      obtain ⟨i,hi,hiw,hif⟩ := representative (T := T) (f := f) hp hw hc n.property
      obtain ⟨j,hj,hjw,hjf⟩ := representative (T := T) (f := f) hp hw hc m.property
      exact ⟨⟨i,hi⟩,⟨j,hj⟩,hiw.symm.trans (h.trans hjw),
        show |cap f c T i - cap f c T j| = |cap f c T n.val - cap f c T m.val| by
          rw [hif,hjf]⟩
    · rintro ⟨n,m,h,rfl⟩
      exact ⟨⟨n.val,n.property.1⟩,⟨m.val,m.property.1⟩,h,rfl⟩
  exact congrArg (fun g : Set ℝ => sSup g / 2) he

/-- A finite comparison valid also when the starting index exceeds the cutoff. -/
theorem finite_approx (hp : 0 < p) (hw : Function.Periodic W p)
    (hc : Function.Periodic c p) (hz : ∀ n, N ≤ n → |z n| ≤ B)
    (h₁ : ∀ n, N ≤ n → n < T → |z n - f n| ≤ δ)
    (h₂ : ∀ n, N ≤ n → T ≤ n → |z n - c n| ≤ δ) :
    |radius W z N - finiteRadius W f c N T p| ≤ δ := by
  rw [← cap_radius_eq hp hw hc]
  apply radius_perturb W hz
  intro n hn
  rw [cap]
  split
  · exact h₁ n hn ‹_›
  · exact h₂ n hn (le_of_not_gt ‹_›)

end
end Joint
