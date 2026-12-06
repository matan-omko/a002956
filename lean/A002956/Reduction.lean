import A002956.Newton
import A002956.Records
import A002956.Analytic

open Asymptotics Filter
namespace A002956
noncomputable section

/-- An unreduced row from the integer Laurent numerator. At n/g≥44 the
offset only translates the polynomial support to nonnegative indices. -/
def shiftedRow (T : ℕ → List (ℤ×ℤ)) (f : ℕ → ℕ → ℝ) (g n : ℕ) : ℝ :=
  if g∣n then ((Nat.totient (n/g):ℝ)/g) *
    Newton.applyShifts (T g) (f g) (n/g-44) else 0

def rawRow := shiftedRow shiftNumerators partitionPart
def tailRow := shiftedRow Newton.remainders (fun g => delta (partitionPart g) (degree g+1))

theorem raw_eq_main_add_tail (g : ℕ) (hg : g∈rows) :
    ∀ᶠ n : ℕ in atTop, rawRow g n = formulaRow partitionPart g n + tailRow g n := by
  have h := Finset.mem_Icc.mp hg
  have hpos : 0<g := h.1
  filter_upwards [eventually_ge_atTop (g*44)] with n hn
  by_cases hd : g∣n
  · have hq : 44 ≤ n/g := (Nat.le_div_iff_mul_le hpos).mpr (by simpa [mul_comm] using hn)
    have hcast : (g:ℝ) ≠ 0 := by exact_mod_cast hpos.ne'
    simp only [rawRow,tailRow,shiftedRow,formulaRow,if_pos hd]
    rw [Newton.exact_row g h.1 h.2]
    simp only [Newton.mainTerm,Nat.sub_add_cancel hq]
    field_simp
    ring
  · simp [rawRow,tailRow,shiftedRow,formulaRow,hd]

theorem row_bound_of_numerator (g : ℕ) (hg : g∈rows)
    (hraw : (fun n => localRow g n - rawRow g n) =O[atTop] remainderScale)
    (htail : tailRow g =O[atTop] remainderScale) :
    (fun n => localRow g n - formulaRow partitionPart g n) =O[atTop] remainderScale := by
  apply (hraw.add htail).congr' _ Filter.EventuallyEq.rfl
  filter_upwards [raw_eq_main_add_tail g hg] with n hn
  simp only [hn]
  ring

/-- A fixed shift of the first omitted difference. Multiplying by a Laurent coefficient
and summing over its finite support preserves the same error order. -/
def diffAt (g : ℕ) (s : ℤ) (n : ℕ) : ℝ :=
  if g ∣ n then ((Nat.totient (n/g):ℝ)/g) *
    delta (partitionPart g) (degree g+1) (n/g-44+(44+s).toNat) else 0

theorem tail_of_differences (g : ℕ)
    (h : ∀ t ∈ Newton.remainders g, diffAt g t.1 =O[atTop] remainderScale) :
    tailRow g =O[atTop] remainderScale := by
  let act (ts : List (ℤ×ℤ)) (n : ℕ) : ℝ := if g ∣ n then ((Nat.totient (n/g):ℝ)/g) *
    Newton.applyShifts ts (delta (partitionPart g) (degree g+1)) (n/g-44) else 0
  have go (ts : List (ℤ×ℤ)) (hs : ∀ t ∈ ts, diffAt g t.1 =O[atTop] remainderScale) :
      act ts =O[atTop] remainderScale := by
    induction ts with
    | nil =>
      simpa [act,Newton.applyShifts] using (show (fun _ : ℕ => (0:ℝ)) =O[atTop] remainderScale from isBigO_zero _ _)
    | cons t ts ih =>
      obtain ⟨s,c⟩ := t
      have hh := (hs (s,c) (by simp)).const_mul_left (c:ℝ)
      have ht := ih (fun x hx => hs x (List.mem_cons_of_mem _ hx))
      apply (hh.add ht).congr' _ Filter.EventuallyEq.rfl
      filter_upwards with n
      by_cases hd : g ∣ n
      · simp [act,Newton.applyShifts,diffAt,hd]; ring
      · simp [act,diffAt,hd]
  exact go (Newton.remainders g) h

/-- The two remaining combinatorial counts can be supplied independently of
the elementary approximation to the colored partitions. -/
theorem partition_target_of_counts
    (exceptions : Records.exceptional =O[atTop] remainderScale)
    (localCounts : ∀ g ∈ rows, (fun n => localRow g n - rawRow g n) =O[atTop] remainderScale)
    (tails : ∀ g ∈ rows, tailRow g =O[atTop] remainderScale) : Target E :=
  partition_target (Records.localization_of_exceptional exceptions)
    (fun g hg => row_bound_of_numerator g hg (localCounts g hg) (tails g hg))

theorem targets_of_counts
    (exceptions : Records.exceptional =O[atTop] remainderScale)
    (localCounts : ∀ g ∈ rows, (fun n => localRow g n - rawRow g n) =O[atTop] remainderScale)
    (tails : ∀ g ∈ rows, tailRow g =O[atTop] remainderScale)
    (analytic : ColoredAsymptotics) : Target E ∧ Target F :=
  targets_of_estimates ⟨Records.localization_of_exceptional exceptions,
    fun g hg => row_bound_of_numerator g hg (localCounts g hg) (tails g hg),
    weighted_replacement analytic⟩

end
end A002956
