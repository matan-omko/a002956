import A002956.LowMark
import A002956.DeepTail

namespace A002956.Low
open Finset Elementary Descent LiftedParts
open SieveRates (Ready heights height_room sum_clip)
open DeepTail (shortSet Far)
noncomputable section

/-- The finite part uses scaled marking. The large-pair part is unchanged. -/
def marking (A n g b : ℕ) :=
  if g+b ≤ A then marks (n/g) else Sparse.cutoff (1/800000) n

def retainedBound (g b n : ℕ) : ℝ :=
  if g ∣ n then ((n/g).totient:ℝ)*Majorant.partBound g (n/g) b (marks (n/g)) else 0

theorem retain_nonneg (g b n : ℕ) : 0 ≤ retainedBound g b n := by
  unfold retainedBound; split <;> positivity

def finiteCost (L A n : ℕ) :=
  ∑ g ∈ Icc 1 A, ∑ b ∈ shortSet L A g, retainedBound g b n

theorem omitted_pointwise {L n A k : ℕ} (hr : Ready n) (hl : Far k A n) :
    Deep.omitted L (marking A) n ≤ finiteCost L A n + Z n/(n:ℝ)^(k+1) := by
  have hn := hr.pos
  let D := Deep.dropped L (Near.K (heights n))
  let z := Z n/(n:ℝ)^(k+4)
  let f (g b : ℕ) := ((n/g).totient:ℝ) * Majorant.partBound g (n/g) b (marking A n g b)
  let cut (g b : ℕ) := if b ∈ shortSet L A g then retainedBound g b n else 0
  let row (g : ℕ) := if g ∈ Icc 1 A then ∑ b ∈ shortSet L A g, retainedBound g b n else 0
  have hz : 0 ≤ z := div_nonneg (zpos _).le (by positivity)
  have hc (g b : ℕ) : 0≤cut g b := by unfold cut; split; exact retain_nonneg _ _ _; exact le_rfl
  have one (g : ℕ) (hg : g∈n.divisors) (b : ℕ) (hb : b∈D g) :
      f g b ≤ (if g ∈ Icc 1 A then cut g b else 0) + n*z := by
    have gp := Nat.pos_of_mem_divisors hg
    have ht : ((n/g).totient:ℝ) ≤ n := by
      exact_mod_cast (Nat.totient_le _).trans (Nat.div_le_self n g)
    by_cases h : g+b≤A
    · have h1 : g∈Icc 1 A := mem_Icc.mpr ⟨gp,by omega⟩
      have h2 : b∈shortSet L A g := mem_filter.mpr ⟨mem_range.mpr (by omega),(mem_filter.mp hb).2⟩
      simp only [f,marking,if_pos h,if_pos h1,cut,if_pos h2,retainedBound,
        if_pos (Nat.dvd_of_mem_divisors hg)]
      exact le_add_of_nonneg_right (by positivity)
    · have hx := hl g hg b (mem_range.mp (mem_filter.mp hb).1) (by omega)
      unfold f marking
      rw [if_neg h]
      apply le_trans (mul_le_mul ht hx (by positivity) (by positivity))
      exact le_add_of_nonneg_left (by split; exact hc _ _; exact le_rfl)
  have rowsum (g : ℕ) (hg : g∈n.divisors) :
      (∑ b ∈ D g, f g b) ≤ row g + n*(n*z) := by
    have hd : (D g).card ≤ n := by
      apply le_trans _ (card_range n).le
      apply card_le_card
      intro b hb
      have h := mem_range.mp (mem_filter.mp hb).1
      unfold Near.K at h
      have gp := Nat.pos_of_mem_divisors hg
      obtain ⟨q,rfl⟩ := Nat.dvd_of_mem_divisors hg
      have hq := height_room gp hr
      exact mem_range.mpr (by have := Nat.le_mul_of_pos_left q gp; omega)
    apply (sum_le_sum (one g hg)).trans
    rw [sum_add_distrib,sum_const,nsmul_eq_mul]
    apply add_le_add _ (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hd) (by positivity))
    by_cases h : g ∈ Icc 1 A
    · simp only [row,if_pos h,cut]
      exact sum_clip _ _ _ (fun _ => retain_nonneg _ _ _)
    · simp only [row,if_neg h,sum_const_zero,le_refl]
  have eq : Deep.omitted L (marking A) n = ∑ g ∈ n.divisors, ∑ b ∈ D g, f g b := by
    simp only [Deep.omitted,Deep.omittedBound,Nat.cast_sum,Nat.cast_mul,mul_sum,D,f]
  rw [eq]
  apply (sum_le_sum rowsum).trans
  rw [sum_add_distrib,sum_const,nsmul_eq_mul]
  apply add_le_add
  · exact sum_clip n.divisors (Icc 1 A) (fun g => ∑ b ∈ shortSet L A g, retainedBound g b n)
      (fun g => sum_nonneg (fun b _ => retain_nonneg g b n))
  · have hp := zpos n
    calc
      _ ≤ (n:ℝ)*(n*(n*z)) := mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.card_divisors_le_self n) (by positivity)
      _ = Z n/(n:ℝ)^(k+1) := by
        unfold z
        rw [show k+4=(k+1)+3 by omega,pow_add]
        field_simp
        ring

end
end A002956.Low
