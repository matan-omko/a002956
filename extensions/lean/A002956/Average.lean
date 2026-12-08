import A002956.Unbalanced
import A002956.Bridge

namespace A002956.Balance
open Filter Asymptotics LiftedParts Finset
noncomputable section

def error (g b q : ℕ) : ℝ := localCount g b q - (freeCount g b q:ℝ)/g
def shifted (g b q : ℕ) := q+b+Nat.sqrt q*spanCost g b 5

theorem window (g b q : ℕ) (hq : 1≤q) :
    q ≤ shifted g b q ∧ (shifted g b q:ℝ) ≤ q +
      ((b:ℝ)+spanCost g b 5)*Real.sqrt q := by
  have hs : (Nat.sqrt q:ℝ) ≤ Real.sqrt q :=
    Real.le_sqrt_of_sq_le (by exact_mod_cast Nat.sqrt_le' q)
  have h1 : 1 ≤ Real.sqrt q := Real.one_le_sqrt.mpr (by exact_mod_cast hq)
  unfold shifted
  refine ⟨by omega,?_⟩
  push_cast
  nlinarith [mul_le_mul_of_nonneg_left h1 (show (0:ℝ)≤b by positivity),
    mul_le_mul_of_nonneg_right hs (show (0:ℝ)≤spanCost g b 5 by positivity)]

theorem local_estimate {g : ℕ} (hg : 0<g) (win : WindowGrowth g) (b : ℕ) :
    ∃ C : ℝ, 0≤C ∧ ∀ᶠ q : ℕ in atTop,
      |error g b q| * (q:ℝ)^(9/4:ℝ) ≤ C*partitionPart 1 (g*q) := by
  obtain ⟨D,hD,hb⟩ := win (shifted g b) _ (by positivity) (window g b)
  refine ⟨Nat.card (Ledger g b)*D,by positivity,?_⟩
  filter_upwards [hb,eventually_ge_atTop (2*(b+5+1)+1)] with q h hq
  have h0 : (0:ℝ)<q := by exact_mod_cast (show 0<q by omega)
  have h1 : (1:ℝ)≤q := by exact_mod_cast (show 1≤q by omega)
  have hf := balance_bound (q:=q) (r:=5) (b:=b) hg (by omega) (Nat.sqrt q)
  have hs := (mul_le_mul_of_nonneg_left (sqrt_factor q 5)
    (abs_nonneg (error g b q))).trans hf
  have hcost : (9/4:ℝ) ≤ ((5:ℕ):ℝ)/2 + colorOrder g := by
    have hp : (1:ℝ)≤g := by exact_mod_cast hg
    unfold colorOrder; push_cast; linarith
  apply (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le h1 hcost)
    (abs_nonneg _)).trans
  rw [Real.rpow_add h0,← mul_assoc]
  apply (mul_le_mul_of_nonneg_right hs (by positivity : 0 ≤ (q:ℝ)^colorOrder g)).trans
  rw [mul_assoc,mul_assoc]
  exact mul_le_mul_of_nonneg_left h (by positivity)

def term (g b n : ℕ) : ℝ :=
  if g∣n then (n/g).totient * error g b (n/g) else 0

theorem term_rate {g : ℕ} (hg : 0<g) (win : WindowGrowth g) (b : ℕ) :
    term g b =O[atTop] remainderScale := by
  obtain ⟨C,hC,hb⟩ := local_estimate hg win b
  obtain ⟨N,hN⟩ := eventually_atTop.mp hb
  have rg : 0<(g:ℝ) := by exact_mod_cast hg
  apply isBigO_iff.mpr
  refine ⟨(g:ℝ)^(9/4:ℝ)*C, eventually_atTop.mpr ⟨g*(N+1),?_⟩⟩
  intro n hn
  by_cases hd : g∣n
  · obtain ⟨q,rfl⟩ := hd
    have hh := Nat.le_of_mul_le_mul_left hn hg
    have hq : 0<q := by omega
    have qp : (0:ℝ)<q := by exact_mod_cast hq
    have hp := hN q (by omega)
    have tg : (q.totient:ℝ)≤(g*q).totient := by
      exact_mod_cast Nat.le_of_dvd (Nat.totient_pos.mpr (Nat.mul_pos hg hq))
        (Nat.totient_dvd_of_dvd (dvd_mul_left q g))
    have hpos : 0 ≤ remainderScale (g*q) := by unfold remainderScale scale rate; positivity
    have compare := mul_le_mul tg hp (by positivity) (by positivity)
    simp only [term,if_pos (dvd_mul_right g q),Nat.mul_div_cancel_left _ hg,
      Real.norm_eq_abs,abs_of_nonneg hpos,abs_mul,Nat.abs_cast]
    unfold remainderScale scale rate
    rw [← mul_div_assoc,mul_one,← mul_div_assoc,le_div_iff₀ (by positivity)]
    rw [Nat.cast_mul,Real.mul_rpow rg.le qp.le]
    unfold partitionPart at compare
    convert mul_le_mul_of_nonneg_left compare (by positivity : (0:ℝ) ≤ (g:ℝ)^(9/4:ℝ)) using 1 <;> ring
  · simp only [term,if_neg hd,norm_zero]
    positivity

def averageRow (g n : ℕ) : ℝ :=
  if g∣n then ((n/g).totient:ℝ)/g *
      ∑ b ∈ range (maxDefect g+1), (freeCount g b (n/g):ℝ) else 0

theorem row_rate {g : ℕ} (hg : 0<g) (win : WindowGrowth g) :
    (fun n => localRow g n-averageRow g n) =O[atTop] remainderScale := by
  have e : (fun n => localRow g n-averageRow g n) =
      (fun n => ∑ b ∈ range (maxDefect g+1), term g b n) := by
    funext n
    by_cases hd : g∣n
    · simp only [localRow,averageRow,term,if_pos hd,mul_sum,← sum_sub_distrib]
      apply sum_congr rfl
      intro b _
      unfold error
      ring
    · simp [localRow,averageRow,term,hd]
  rw [e]
  exact IsBigO.sum (fun b _ => term_rate hg win b)

open Descent Near in
theorem targets (tr : Elementary.Truncation) {β : ℝ} (hb : 0≤β) (ht : β<1/2)
    {k S : ℕ → ℕ} {H : ℕ → ℕ → ℕ} {x : ℕ → ℕ → ℝ} {M : ℕ → ℕ → ℕ → ℕ}
    (ok : ∀ᶠ n in atTop, Majorant.Admissible n (k n) (K (H n)) (x n))
    (shape : ∀ᶠ n in atTop, ∀ [NeZero n], StructureAt n (S n) (Sparse.cutoff β n) (rounds n))
    (bound : (fun n => numeric n (k n) (S n) (H n) (M n) (x n)) =O[atTop] remainderScale)
    (raw : ∀ g ∈ rows, (fun n => averageRow g n - rawRow g n) =O[atTop] remainderScale) :
    Target E ∧ Target F := by
  apply structured_targets tr hb ht ok shape bound
  intro g hg
  have hh := (row_rate (mem_Icc.mp hg).1 (Elementary.window tr hg)).add (raw g hg)
  simpa only [sub_add_sub_cancel] using hh

end
end A002956.Balance
