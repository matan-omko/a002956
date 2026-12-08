import Sparse
import FiberMinimax

/-! # Sharp query budgets at prescribed accuracies

Each target row has two jumps. Keep exactly those valuation thresholds
at which the absolute jump exceeds twice the allowed error. The same
interval packing solves the resulting simultaneous recovery problem.
-/

namespace Minimax.Sparse
open Finset Dictionary
noncomputable section

variable {D : Dictionary} {S : Set ℕ} {R : Levels} {ε : ℕ → ℕ → ℝ}

/-- A separate scalar decoder for each requested prime power, all using the same readings. -/
def Accurate (D : Dictionary) (R : Levels) (ε : ℕ → ℕ → ℝ) (S : Set ℕ) :=
  ∀ p e, (p,e) ∈ R → ∃ g : (S → ℝ) → ℝ, ∀ n, |D.w (p^e) n - g (D.observe S n)| ≤ ε p e

def marks (D : Dictionary) (R : Levels) (ε : ℕ → ℕ → ℝ) : Levels :=
  (R.filter fun (p,e) => 2 * ε p e < D.w (p^e) (p^e)) ∪
    (R.filter fun (p,e) => 2 * ε p e < D.w (p^e) (p^e) - D.w (p^e) 0).image
      (fun z => (z.1,z.2+1))

theorem marks_valid (D : Dictionary) (hR : Valid R) (ε : ℕ → ℕ → ℝ) :
    Valid (marks D R ε) := by
  intro p e h
  rcases mem_union.mp h with a|a
  · exact hR p e (mem_filter.mp a).1
  obtain ⟨⟨q,j⟩,hj,eq⟩ := mem_image.mp a
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
  exact ⟨(hR q j (mem_filter.mp hj).1).1,Nat.succ_pos _⟩

theorem jumps_iff (D : Dictionary) {p e : ℕ} (hp : p.Prime) (he : 0 < e)
    {r : ℝ} (hr : 0 ≤ r) :
    (∃ g : (S → ℝ) → ℝ, ∀ n, |D.w (p^e) n - g (D.observe S n)| ≤ r) ↔
    (2*r < D.w (p^e) (p^e) → Known S p e) ∧
    (2*r < D.w (p^e) (p^e) - D.w (p^e) 0 → Known S p (e+1)) := by
  classical
  have hs : Seen S p e ↔ Known S p e ∧ Known S p (e+1) := by
    simp only [Known, Seen, Nat.add_sub_cancel, show 1 < e+1 by omega, true_and]
    tauto
  have hh : (∃ g : (S → ℝ) → ℝ, ∀ n, |D.w (p^e) n - g (D.observe S n)| ≤ r) ↔
      D.primeGap S p e ≤ 2*r := by
    rw [FiberMinimax.feasible_iff]
    refine ⟨fun h => ?_,fun h _ _ eq => (D.primeGap_bound hp he eq).trans h⟩
    obtain ⟨x,y,_,_,eq,hg⟩ := D.primeGap_witness S hp he
    rw [← hg]
    exact (le_abs_self _).trans (h x y eq)
  rw [hh,primeGap]
  have hb := (D.bounds hp he).1
  by_cases h : Known S p e
  · by_cases h' : Known S p (e+1)
    · simp [hs,h,h',hr]
    simp [hs,h,h',not_lt]
  simp only [hs,h,false_and,if_false,sub_zero,imp_false,not_lt]
  exact ⟨fun ha => ⟨ha,fun h' => False.elim (by linarith)⟩, And.left⟩

theorem accurate_iff (hR : Valid R) (hε : ∀ p e, (p,e) ∈ R → 0 ≤ ε p e) :
    Accurate D R ε S ↔ Tests D (marks D R ε) S := by
  have hj (p e : ℕ) (h : (p,e) ∈ R) :=
    jumps_iff D (S:=S) (hR p e h).1 (hR p e h).2 (hε p e h)
  constructor
  · intro h p e ht
    obtain ⟨hp,he⟩ := marks_valid D hR ε p e ht
    apply (known_iff D hp he).mp
    rcases mem_union.mp ht with a|a
    · obtain ⟨hm,hl⟩ := mem_filter.mp a
      exact ((hj p e hm).mp (h p e hm)).1 hl
    obtain ⟨⟨q,j⟩,hv,eq⟩ := mem_image.mp a
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
    obtain ⟨hm,hl⟩ := mem_filter.mp hv
    exact ((hj q j hm).mp (h q j hm)).2 hl
  · intro h p e ht
    obtain ⟨hp,he⟩ := hR p e ht
    apply (hj p e ht).mpr
    exact ⟨fun hl => (known_iff D hp he).mpr
      (h p e (mem_union_left _ (mem_filter.mpr ⟨ht,hl⟩))),
      fun hl => (known_iff D hp (Nat.succ_pos e)).mpr
        (h p _ (mem_union_right _ (mem_image.mpr ⟨(p,e),mem_filter.mpr ⟨ht,hl⟩,rfl⟩)))⟩

theorem accuracy_minmax (D : Dictionary) (hR : Valid R) (hε : ∀ p e, (p,e) ∈ R → 0 ≤ ε p e) :
    Accurate D R ε (queries (marks D R ε)) ∧
    IsLeast {k | ∃ V : Finset ℕ, 0 ∉ V ∧ Accurate D R ε V ∧ V.card = k}
      (greedy (marks D R ε)).card ∧
    IsGreatest {k | ∃ P ⊆ marks D R ε, Packed P ∧ P.card = k} (greedy (marks D R ε)).card := by
  simp only [accurate_iff hR hε]
  have h := minmax D (marks_valid D hR ε)
  exact ⟨h.1,h.2.2⟩

theorem marks_zero (D : Dictionary) (hR : Valid R) :
    marks D R (fun _ _ => 0) = levels R := by
  unfold marks levels
  have h (z : ℕ × ℕ) (hz : z ∈ R) := D.bounds (hR z.1 z.2 hz).1 (hR z.1 z.2 hz).2
  rw [filter_true_of_mem (fun z hz => by simpa using (h z hz).1.trans (h z hz).2),
    filter_true_of_mem (fun z hz => by simpa using sub_pos.mpr (h z hz).2)]

theorem accurate_zero (hR : Valid R) :
    Accurate D R (fun _ _ => 0) S ↔ Rows D R S := by
  rw [accurate_iff hR (fun _ _ _ => le_rfl), marks_zero D hR, rows_iff hR]

/-- Exact feasibility at every budget, including zero. -/
theorem budget_iff (D : Dictionary) (hR : Valid R) (hε : ∀ p e, (p,e) ∈ R → 0 ≤ ε p e)
    (b : ℕ) :
    (∃ V : Finset ℕ, 0 ∉ V ∧ V.card ≤ b ∧ Accurate D R ε V) ↔
      (greedy (marks D R ε)).card ≤ b := by
  have h := (accuracy_minmax D hR hε).2.1
  constructor
  · rintro ⟨V,hz,hc,hv⟩
    exact (h.2 ⟨V,hz,hv,rfl⟩).trans hc
  · intro hle
    obtain ⟨V,hz,hv,hc⟩ := h.1
    exact ⟨V,hz,hc.le.trans hle,hv⟩

end
end Minimax.Sparse
