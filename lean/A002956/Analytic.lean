import A002956.Asymptotic

namespace A002956
open Asymptotics Filter
noncomputable section

/-- Relative order of the first omitted Bessel term. -/
def omittedOrder (g : ℕ) : ℝ := ((degree g:ℝ)+1)/2
def colorOrder (g : ℕ) : ℝ := ((g:ℝ)-1)/4

theorem order_sum {g : ℕ} (hg : 1≤g) (h9 : g≤9) :
    (9/4 : ℝ) ≤ colorOrder g + omittedOrder g := by
  interval_cases g <;> norm_num [colorOrder, omittedOrder, degree]

/-- The published fixed-color estimates act at the partition argument m, without
weights, finite differences, totients or the atom sequence. -/
structure ColoredAsymptotics : Prop where
  truncation : ∀ g ∈ rows, ∃ C : ℝ, 0≤C ∧ ∀ᶠ m : ℕ in atTop,
    |partitionPart g m - elementaryPart g m| ≤
      C * partitionPart g m / (m:ℝ)^(omittedOrder g)
  comparison : ∀ g ∈ rows, ∀ s ≤ degree g, ∃ D : ℝ, 0≤D ∧ ∀ᶠ m : ℕ in atTop,
    partitionPart g (m+s) ≤ D * partitionPart 1 (g*m) / ((g*m:ℕ):ℝ)^(colorOrder g)

/-- On multiples n=gm the factor m^(-r) costs only the fixed factor g^r. -/
theorem weighted_replacement (h : ColoredAsymptotics) (g : ℕ) (hg : g∈rows)
    (s : ℕ) (hs : s≤degree g) :
    weightedError g (partitionPart g) (elementaryPart g) 0 s =O[atTop] remainderScale := by
  have hg' := Finset.mem_Icc.mp hg
  let r := omittedOrder g
  let c := colorOrder g
  have hr : 0≤r := by dsimp [r,omittedOrder]; positivity
  have hc : 9/4≤c+r := order_sum hg'.1 hg'.2
  obtain ⟨C,hC,happrox⟩ := h.truncation g hg
  obtain ⟨D,hD,hcomp⟩ := h.comparison g hg s hs
  obtain ⟨A,hA⟩ := eventually_atTop.mp happrox
  obtain ⟨B,hB⟩ := eventually_atTop.mp hcomp
  apply isBigO_iff.mpr
  refine ⟨C*D*(g:ℝ)^r, eventually_atTop.mpr ⟨g*(A+B+1),?_⟩⟩
  intro n hn
  have gpos : 0<g := by omega
  have rg : 0<(g:ℝ) := by exact_mod_cast gpos
  have hK : 0≤C*D*(g:ℝ)^r := by positivity
  by_cases hd : g ∣ n
  · obtain ⟨m,rfl⟩ := hd
    have hm := (Nat.le_of_mul_le_mul_left hn gpos)
    have hm0 : 0<m := by omega
    have rm : 0<(m:ℝ) := by exact_mod_cast hm0
    have large : 1≤(g:ℝ)*(m:ℝ) := by exact_mod_cast Nat.mul_pos gpos hm0
    have tm : (Nat.totient m:ℝ) ≤ Nat.totient (g*m) := by
      exact_mod_cast Nat.le_of_dvd (Nat.totient_pos.mpr (Nat.mul_pos gpos hm0))
        (Nat.totient_dvd_of_dvd (dvd_mul_left m g))
    have ha := hA (m+s) (by omega)
    have hb := hB m (by omega)
    have hp : 0<(m:ℝ)^r := Real.rpow_pos_of_pos rm _
    have hgpow : 0<(g:ℝ)^r := Real.rpow_pos_of_pos rg _
    have hpow : 0<((g:ℝ)*m)^c := Real.rpow_pos_of_pos (mul_pos rg rm) _
    have hpow2 : 0<((g:ℝ)*m)^(9/4:ℝ) := Real.rpow_pos_of_pos (mul_pos rg rm) _
    have mshift : (m:ℝ)^r ≤ ((m+s:ℕ):ℝ)^r :=
      Real.rpow_le_rpow rm.le (by exact_mod_cast Nat.le_add_right m s) hr
    have hlocal : |partitionPart g (m+s)-elementaryPart g (m+s)| *(m:ℝ)^r ≤
        C*partitionPart g (m+s) := by
      apply le_trans (mul_le_mul_of_nonneg_left mshift (abs_nonneg _))
      exact (le_div_iff₀ (lt_of_lt_of_le hp mshift)).mp ha
    push_cast at hb
    have hglobal := (le_div_iff₀ hpow).mp hb
    have hpower : ((g:ℝ)*m)^(9/4:ℝ) ≤ ((g:ℝ)*m)^c * ((g:ℝ)^r*(m:ℝ)^r) := by
      rw [← Real.mul_rpow rg.le rm.le, ← Real.rpow_add (mul_pos rg rm)]
      exact Real.rpow_le_rpow_of_exponent_le large hc
    have combined : |partitionPart g (m+s)-elementaryPart g (m+s)| * ((g:ℝ)*m)^(9/4:ℝ)
        ≤ C*D*(g:ℝ)^r*partitionPart 1 (g*m) := by
      calc
        _ ≤ |partitionPart g (m+s)-elementaryPart g (m+s)| *
            (((g:ℝ)*m)^c * ((g:ℝ)^r*(m:ℝ)^r)) := mul_le_mul_of_nonneg_left hpower (abs_nonneg _)
        _ = (|partitionPart g (m+s)-elementaryPart g (m+s)| *(m:ℝ)^r) *
            (((g:ℝ)*m)^c * (g:ℝ)^r) := by ring
        _ ≤ (C*partitionPart g (m+s)) * (((g:ℝ)*m)^c * (g:ℝ)^r) :=
          mul_le_mul_of_nonneg_right hlocal (by positivity)
        _ = (C*(g:ℝ)^r) * (partitionPart g (m+s) * ((g:ℝ)*m)^c) := by ring
        _ ≤ (C*(g:ℝ)^r) * (D*partitionPart 1 (g*m)) :=
          mul_le_mul_of_nonneg_left hglobal (by positivity)
        _ = _ := by ring
    have pn : 0 ≤ partitionPart 1 (g*m) := by unfold partitionPart; positivity
    have hrm : 0 ≤ remainderScale (g*m) := by unfold remainderScale scale rate; positivity
    simp only [weightedError, if_pos (dvd_mul_right g m), Nat.mul_div_cancel_left _ gpos,
      delta, Real.norm_eq_abs, abs_mul, Nat.abs_cast, abs_of_nonneg hrm]
    unfold remainderScale scale rate
    push_cast
    rw [← mul_div_assoc, mul_one, ← mul_div_assoc, le_div_iff₀ hpow2]
    change (Nat.totient m:ℝ) * |partitionPart g (m+s)-elementaryPart g (m+s)| *
      ((g:ℝ)*m)^(9/4:ℝ) ≤ C*D*(g:ℝ)^r*((Nat.totient (g*m):ℝ)*partitionPart 1 (g*m))
    calc
      _ = (Nat.totient m:ℝ) * (|partitionPart g (m+s)-elementaryPart g (m+s)| *
          ((g:ℝ)*m)^(9/4:ℝ)) := by ring
      _ ≤ (Nat.totient (g*m):ℝ) * (C*D*(g:ℝ)^r*partitionPart 1 (g*m)) :=
        mul_le_mul tm combined (by positivity) (by positivity)
      _ = _ := by ring
  · simpa [weightedError,hd] using mul_nonneg hK (norm_nonneg (remainderScale n))

end
end A002956
