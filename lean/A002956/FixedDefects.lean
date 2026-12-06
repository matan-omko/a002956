import A002956.Profiles
import A002956.Analytic

namespace A002956.LiftedParts
open Filter Asymptotics
noncomputable section

def depth (b : ℕ) := if b=0 then 0 else b/2+1
def argument (b q : ℕ) := if b=0 then q+b else shiftedSize q b (Nat.sqrt q)
def price (g b : ℕ) : ℝ := (Nat.card (KernelCode g):ℝ) * partitions g b

theorem sqrt_factor (q d : ℕ) :
    (q:ℝ)^((d:ℝ)/2) ≤ ((Nat.sqrt q:ℝ)+1)^d := by
  have hh : Real.sqrt (q:ℝ) ≤ (Nat.sqrt q:ℝ)+1 := by
    apply Real.sqrt_le_iff.mpr
    exact ⟨by positivity,by exact_mod_cast (Nat.lt_succ_sqrt' q).le⟩
  rw [show (d:ℝ)/2 = (1/2:ℝ)*d by ring,Real.rpow_mul_natCast (by positivity),← Real.sqrt_eq_rpow]
  exact pow_le_pow_left₀ (Real.sqrt_nonneg _) hh d

/-- The full half-power per prohibited pattern is an exact inequality at
the shifted partition argument, before any analytic estimates are used. -/
theorem half_powers {g q b : ℕ} (hg : 0<g) (room : 2*b<q) (spare : b+2<q) :
    (localCount g b q:ℝ)*(q:ℝ)^((depth b:ℝ)/2) ≤
      price g b * partitionPart g (argument b q) := by
  have hh : localCount g b q * (Nat.sqrt q+1)^depth b ≤
      Nat.card (KernelCode g)*partitions g b*partitions g (argument b q) := by
    by_cases hb : b=0
    · simpa [hb,argument,depth] using local_crude hg room
    · simpa only [argument,depth,if_neg hb] using local_bound hg (Nat.pos_of_ne_zero hb)
        room spare (Nat.sqrt q)
  apply (mul_le_mul_of_nonneg_left (sqrt_factor q (depth b))
    (Nat.cast_nonneg (α:=ℝ) (localCount g b q))).trans
  unfold price partitionPart
  exact_mod_cast hh

theorem cost_eq {g : ℕ} (hg : 0<g) (b : ℕ) :
    colorOrder g + (depth b:ℝ)/2 = (quarterCost g b:ℝ)/4 := by
  unfold colorOrder depth quarterCost
  split_ifs <;> push_cast [Nat.cast_sub (show 1≤g from hg)] <;> ring

/-- The remaining analytic input for a single fixed (g,b) is a comparison
of ordinary colored-partition counts at arguments differing by O(sqrt q). -/
def ShiftComparison (g b : ℕ) := ∃ D : ℝ, 0≤D ∧ ∀ᶠ q : ℕ in atTop,
  partitionPart g (argument b q) * (q:ℝ)^colorOrder g ≤ D * partitionPart 1 (g*q)

def defectTerm (g b n : ℕ) : ℝ :=
  if g∣n then (Nat.totient (n/g):ℝ) * localCount g b (n/g) else 0

theorem fixed_omission {g b : ℕ} (hg : 0<g) (drop : 9≤quarterCost g b)
    (growth : ShiftComparison g b) : defectTerm g b =O[atTop] remainderScale := by
  obtain ⟨D,hD,hcomp⟩ := growth
  obtain ⟨N,hN⟩ := eventually_atTop.mp hcomp
  have hprice : 0 ≤ price g b := by unfold price; positivity
  have rg : (0:ℝ)<g := by exact_mod_cast hg
  apply isBigO_iff.mpr
  refine ⟨(g:ℝ)^(9/4:ℝ)*price g b*D, eventually_atTop.mpr ⟨g*(N+2*b+3),?_⟩⟩
  intro n hn
  by_cases hd : g∣n
  · obtain ⟨q,rfl⟩ := hd
    have hh := Nat.le_of_mul_le_mul_left hn hg
    have hq : 0<q := by omega
    have rq : (1:ℝ)≤q := by exact_mod_cast hq
    have qp : (0:ℝ)<q := by exact_mod_cast hq
    have cost : (9/4:ℝ) ≤ colorOrder g+(depth b:ℝ)/2 := by
      rw [cost_eq hg]
      have : (9:ℝ) ≤ quarterCost g b := by exact_mod_cast drop
      linarith
    have hp := half_powers (b:=b) (q:=q) hg (by omega) (by omega)
    have hparts := hN q (by omega)
    have bound : (localCount g b q:ℝ)*(q:ℝ)^(9/4:ℝ) ≤ price g b*D*partitionPart 1 (g*q) := by
      calc
        _ ≤ (localCount g b q:ℝ)*(q:ℝ)^(colorOrder g+(depth b:ℝ)/2) :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le rq cost) (by positivity)
        _ = ((localCount g b q:ℝ)*(q:ℝ)^((depth b:ℝ)/2))*(q:ℝ)^colorOrder g := by
          rw [Real.rpow_add qp]; ring
        _ ≤ _ := (mul_le_mul_of_nonneg_right hp (by positivity : 0≤(q:ℝ)^colorOrder g)).trans
          (by rw [mul_assoc,mul_assoc]; exact mul_le_mul_of_nonneg_left hparts hprice)
    have tg : (q.totient:ℝ)≤(g*q).totient := by
      exact_mod_cast Nat.le_of_dvd (Nat.totient_pos.mpr (Nat.mul_pos hg hq))
        (Nat.totient_dvd_of_dvd (dvd_mul_left q g))
    have hpos : 0 ≤ remainderScale (g*q) := by unfold remainderScale scale rate; positivity
    have hpos' : 0 ≤ partitionPart 1 (g*q) := by unfold partitionPart; positivity
    have compare := mul_le_mul tg bound (by positivity) (by positivity)
    simp only [defectTerm,if_pos (dvd_mul_right g q),Nat.mul_div_cancel_left _ hg,
      Real.norm_eq_abs, abs_of_nonneg hpos,abs_of_nonneg (by positivity :
      (0:ℝ)≤(q.totient:ℝ)*localCount g b q)]
    unfold remainderScale scale rate
    rw [← mul_div_assoc, mul_one, ← mul_div_assoc, le_div_iff₀ (by positivity)]
    rw [Nat.cast_mul,Real.mul_rpow rg.le qp.le]
    unfold partitionPart at compare
    convert mul_le_mul_of_nonneg_left compare (by positivity : (0:ℝ) ≤ (g:ℝ)^(9/4:ℝ)) using 1 <;> ring
  · simp only [defectTerm,if_neg hd,norm_zero]
    positivity

end
end A002956.LiftedParts
