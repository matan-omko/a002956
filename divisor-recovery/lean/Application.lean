import Series
import Schedule
import TotientDictionary
import A002956.PowerMain

/-! # The normalized count of minimal zero-sum multisets in cyclic groups

The coefficient data are chosen from the existing all-orders existence
theorem. There is no conjectural nonvanishing hypothesis.
-/
namespace Minimax.A002956Result
open A002956.Power Filter Topology AsymptoticMinimax
noncomputable section

def rows := Classical.choose exists_local
theorem local_rows : Local rows := Classical.choose_spec exists_local

def diag (i : ℕ) := weight rows i (i+1)
theorem diag_pos (i : ℕ) : 0 < diag i := local_rows.diagonal_pos i

abbrev scales := power (1/4)
theorem separated (s : ℕ) : Scale atTop scales s := scale_power (by norm_num) s
theorem expansion (s : ℕ) : Fits atTop scales s normalized (C rows) :=
  (local_rows.good.little s).tendsto_div_nhds_zero

theorem limit : Tendsto normalized atTop (𝓝 1) := by
  have h := expansion 0
  simp [Fits, AsymptoticMinimax.trunc, scales, power, local_rows.C_zero] at h
  simpa using h.add_const 1

theorem relative {s : ℕ} {u : ℕ → ℝ} {r : ℝ} :
    AtMost atTop (fun n => scales s n * normalized n) normalized u r ↔
    AtMost atTop (scales s) normalized u r := atMost_mul_iff limit

theorem triangular : Triangular Arithmetic.dict (C rows) diag :=
  Arithmetic.dict.series_triangular (weight rows) (fun i => (diag_pos i).ne')

theorem recovery {S : Set ℕ} (hS : S.Finite) (N : ℕ) :
    (∀ i < N, FiberMinimax.Factors (Arithmetic.dict.observe S) (C rows i)) ↔
      Design.Covers N S := triangular.recovers_iff hS

def best (S : Set ℕ) (s : ℕ) :=
  Triangular.feasible Arithmetic.dict S scales normalized s

def sharp (m : ℕ) : ℝ :=
  diag (m-1) * (1 / (m.totient : ℝ) - (if m.Prime then 0 else 1/(m:ℝ))) / 2

theorem sharp_pos {m : ℕ} {S : Set ℕ} (hm : IsLeast (Missing S) m) : 0 < sharp m := by
  have h := first_gt_one hm
  rw [sharp, ← Arithmetic.dict_gap (by omega : 0 < m)]
  exact div_pos (mul_pos (diag_pos _) (Arithmetic.dict.infoGap_pos hm)) (by norm_num)

theorem fixed {S : Set ℕ} {m : ℕ} (hS : S.Finite) (h0 : 0 ∉ S)
    (hm : IsLeast (Missing S) m) : IsLeast (best S (m-1)) (sharp m) := by
  have h := first_gt_one hm
  simpa only [best,sharp,abs_of_pos (diag_pos _),Arithmetic.dict_gap (by omega : 0 < m)]
    using triangular.minimax hS h0 hm (separated _) (expansion _)

theorem prefix_result {L m : ℕ} (hm : IsLeast {k | L < k ∧ IsPrimePow k} m) :
    IsLeast (best (Set.Icc 1 L) (m-1)) (sharp m) :=
  fixed (Set.finite_Icc ..) (by simp) (by rwa [missing_prefix])

def attainable (b s : ℕ) : Set ℝ :=
  {r | ∃ S : Finset ℕ, 0 ∉ S ∧ S.card ≤ b ∧ r ∈ best S s}

theorem optimal {b m : ℕ} (hm : 0 < m) (hle : Design.cost (m-1) ≤ b) (hlt : b < Design.cost m) :
    IsLeast (attainable b (m-1)) (sharp m) := by
  simpa only [attainable,best,sharp,abs_of_pos (diag_pos _),Arithmetic.dict_gap hm]
    using triangular.budget_minimax hm hle hlt (separated _) (expansion _)

theorem every_budget (b : ℕ) :
    ∃ m, Design.Threshold m ∧ Design.cost (m-1) = b ∧
      IsLeast (attainable b (m-1)) (sharp m) := by
  obtain ⟨m,h,hl,hr⟩ := Design.exists_crossing b
  have ht := Design.crossing_iff.mp ⟨h,hl,hr⟩
  exact ⟨m,ht.1,ht.2,optimal h hl hr⟩

theorem linear {s : ℕ} {S : Set ℕ} (h0 : 0 ∉ S) (hm : s+1 ∉ S)
    (hl : ∀ g, 0 < g → g ≤ s → g ∈ S) :
    IsLeast {r | ∃ u, Uses atTop scales s u (fun _ => Arithmetic.dict.Linear S) ∧
        AtMost atTop (scales s) normalized u r}
      (diag s * ((1 / ((s+1).totient : ℝ)) / 2 ^ (s+1).primeFactors.card)) := by
  have h := Arithmetic.dict.linear_series (weight rows) (separated s) (expansion s)
    h0 hm hl (diag_pos s).ne'
  rw [abs_of_pos (show 0 < weight rows s (s+1) from diag_pos s), Dictionary.radius] at h
  have hw : Arithmetic.dict.w (s+1) (s+1) = 1 / ((s+1).totient : ℝ) :=
    Arithmetic.w_diag (Nat.succ_pos s)
  rwa [hw] at h

/-- Restoring the main factor gives the relative error of the original count. -/
theorem relative_actual {s : ℕ} {u : ℕ → ℝ} {r : ℝ} :
    AtMost atTop (fun n => scales s n * A002956.actual n) A002956.actual
      (fun n => A002956.Leading.main n * u n) r ↔
    AtMost atTop (scales s) normalized u r := by
  rw [← relative]
  have eq : ∀ᶠ n in atTop,
      (A002956.actual n - A002956.Leading.main n * u n) / (scales s n * A002956.actual n) =
      (normalized n - u n) / (scales s n * normalized n) := by
    filter_upwards [eventually_gt_atTop 0] with n hn
    have h : A002956.Leading.main n ≠ 0 := by
      have ht := Nat.totient_pos.mpr hn
      unfold A002956.Leading.main
      positivity
    have he : normalized n - u n = (A002956.actual n - A002956.Leading.main n * u n) / A002956.Leading.main n := by
      rw [normalized, sub_div, mul_div_cancel_left₀ _ h]
    rw [he, normalized, ← mul_div_assoc, div_div_div_cancel_right₀ h]
  constructor <;> intro he R hR <;> filter_upwards [eq,he R hR] with n hn hR'
  · rwa [← hn]
  · rwa [hn]

theorem classification {b m : ℕ} (hm : 0 < m) (hlt : b < Design.cost m)
    {T : Finset ℕ} (h0 : 0 ∉ T) (ht : T.card ≤ b) (r : ℝ) :
    r ∈ best T (m-1) ↔ Design.Covers (m-1) T ∧ sharp m ≤ r := by
  simpa only [best,sharp,abs_of_pos (diag_pos _),Arithmetic.dict_gap hm]
    using triangular.budget_iff hm hlt (separated _) (expansion _) h0 ht r

theorem scheduled (b : ℕ) :
    ∃ m, Design.Threshold m ∧ (Design.design (m-1)).card = b ∧ 0 < sharp m ∧
      IsLeast (best (Design.design (m-1)) (m-1)) (sharp m) ∧
      IsLeast (attainable b (m-1)) (sharp m) := by
  obtain ⟨m,h,hl,hr⟩ := Design.exists_crossing b
  obtain ⟨hp,hc⟩ := Design.crossing_iff.mp ⟨h,hl,hr⟩
  have hcard := (Design.card_design (m-1)).trans hc
  have ha := Triangular.at_cut h hr _ hcard.le (Design.design_covers _)
  exact ⟨m,hp,hcard,sharp_pos ha,fixed (Finset.finite_toSet _) (Design.design_pos _) ha,
    optimal h hl hr⟩
end
end Minimax.A002956Result
