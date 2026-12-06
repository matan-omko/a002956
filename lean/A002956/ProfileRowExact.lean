import A002956.ProfileRowTail

namespace A002956.ProfileRow
open Filter Asymptotics Balance Finset Elementary Descent
noncomputable section

/-- A discrete coefficient identity, with no error term or totient weights. -/
def Identity (g : ℕ) : Prop :=
  ∀ᶠ q : ℕ in atTop, ∑ b ∈ range (maxDefect g+1), (count g b q:ℝ) =
    Newton.applyShifts (shiftNumerators g) (partitionPart g) (q-44)

theorem row (tr : Truncation) {g : ℕ} (hg : 0<g) (id : Identity g) :
    (fun n => averageRow g n - rawRow g n) =O[atTop] remainderScale := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp id
  have he : (fun n => averageRow g n - rawRow g n) =ᶠ[atTop]
      (fun n => ∑ b ∈ range (maxDefect g+1), term g b n) := by
    filter_upwards [eventually_ge_atTop (N*g)] with n hn
    by_cases hd : g∣n
    · have hq : N≤n/g := (Nat.le_div_iff_mul_le hg).mpr hn
      simp only [averageRow,rawRow,shiftedRow,term,if_pos hd,← hN (n/g) hq,
        ← mul_sub,← sum_sub_distrib,mul_sum]
    · simp [averageRow,rawRow,shiftedRow,term,hd]
  have hb : (fun n => ∑ b ∈ range (maxDefect g+1), term g b n) =O[atTop] remainderScale :=
    (IsBigO.sum (fun b _ => term_rate hg b)).trans (z_rate tr)
  exact he.trans_isBigO hb

end
end A002956.ProfileRow
