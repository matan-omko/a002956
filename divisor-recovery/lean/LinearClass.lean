import LinearDual

/-! # Arbitrary linear observations and the sharp universal lower bound -/

namespace Minimax.Dictionary
open Finset
noncomputable section

variable (D : Dictionary)

/-- Linear combinations use finitely many observed rows, even for infinite S. -/
def Linear (S : Set ℕ) (f : ℕ → ℝ) : Prop :=
  ∃ (s : Finset ℕ) (v : ℕ → ℝ), ↑s ⊆ S ∧ f = fun n => ∑ g ∈ s, v g * D.w g n

variable {S T : Set ℕ} {f h : ℕ → ℝ} {m : ℕ}

theorem linear_row (hm : m ∈ S) : D.Linear S (D.w m) := by
  refine ⟨{m},fun _ => 1,by simpa using hm,?_⟩
  ext n
  simp

theorem linear_zero (S : Set ℕ) : D.Linear S 0 := by
  exact ⟨∅,fun _ => 0,by simp,by ext; simp⟩

variable {D}

theorem Linear.mono (hf : D.Linear S f) (hst : S ⊆ T) : D.Linear T f := by
  obtain ⟨s,v,hs,h⟩ := hf
  exact ⟨s,v,hs.trans hst,h⟩

theorem Linear.smul (hf : D.Linear S f) (c : ℝ) : D.Linear S (c • f) := by
  obtain ⟨s,v,hs,rfl⟩ := hf
  refine ⟨s,fun g => c * v g,hs,?_⟩
  ext n
  simp [Finset.mul_sum,mul_assoc]

theorem Linear.add (hf : D.Linear S f) (hh : D.Linear S h) : D.Linear S (f+h) := by
  obtain ⟨s,v,hs,rfl⟩ := hf
  obtain ⟨t,u,ht,rfl⟩ := hh
  refine ⟨s ∪ t,fun g => (if g ∈ s then v g else 0) + (if g ∈ t then u g else 0),
    by simpa using Set.union_subset hs ht,?_⟩
  ext n
  simp only [Pi.add_apply,add_mul,sum_add_distrib,ite_mul,zero_mul,← sum_filter]
  rw [show (s ∪ t).filter (· ∈ s) = s by ext; simp; tauto,
    show (s ∪ t).filter (· ∈ t) = t by ext; simp; tauto]

theorem Linear.sub (hf : D.Linear S f) (hh : D.Linear S h) : D.Linear S (f-h) := by
  simpa [sub_eq_add_neg] using hf.add (hh.smul (-1))

theorem Linear.killed (hf : D.Linear S f) (hS : m ∉ S) (E : D.Extractor m) :
    E.L f = 0 := by
  obtain ⟨s,v,hs,rfl⟩ := hf
  rw [show (fun n => ∑ g ∈ s, v g * D.w g n) = ∑ g ∈ s, v g • D.w g by
    ext n; simp [Finset.sum_apply],map_sum]
  exact sum_eq_zero fun g hg => by
    rw [map_smul,E.delta,if_neg (show g ≠ m from fun h => hS (h ▸ hs hg)),smul_zero]

theorem Extractor.sum (E : D.Extractor m) (s : Finset ℕ) (v : ℕ → ℝ) (hm : m ∈ s) :
    E.L (fun n => ∑ g ∈ s, v g * D.w g n) = v m * D.radius m := by
  rw [show (fun n => ∑ g ∈ s, v g * D.w g n) = ∑ g ∈ s, v g • D.w g by
    ext n; simp [Finset.sum_apply],map_sum]
  simp [map_smul,E.delta,mul_ite,Finset.sum_ite_eq',hm]

variable (D)

/-- A divisor of m already witnesses the obstruction, no matter which
other rows are available. -/
theorem linear_lower_box {C : ℝ} (hm : 0 < m) (hS : m ∉ S) (hf : D.Linear S f)
    (hb : ∀ n : ℕ, n ∣ m → |D.w m n - f n| ≤ C) : D.radius m ≤ C := by
  obtain ⟨E⟩ := D.extractor_exists hm
  have h := (E.tight (D.w m - f) C hb).1
  rwa [map_sub,E.delta,if_pos rfl,hf.killed hS E,sub_zero,abs_of_pos (D.radius_pos hm)] at h

theorem linear_lower {C : ℝ} (hm : 0 < m) (hS : m ∉ S) (hf : D.Linear S f)
    (hb : ∀ n : ℕ, 0 < n → |D.w m n - f n| ≤ C) : D.radius m ≤ C :=
  D.linear_lower_box hm hS hf fun n hn => hb n (Nat.pos_of_dvd_of_pos hn hm)

end
end Minimax.Dictionary
