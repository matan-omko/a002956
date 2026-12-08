import A002956.OmissionSum
import A002956.DeepScale
import A002956.LargePairAux
import A002956.Coefficient
import A002956.DeepCount

namespace A002956.DeepTail
open Deep Filter Asymptotics Majorant LiftedParts Elementary Descent
noncomputable section


/-- At a fixed pair, the threshold is the sum of the independent savings
from the colour exponent and the forbidden subsums. -/
theorem fixed_term_rate {L g b : ℕ} (hg : 0<g) (drop : L≤quarterCost g b)
    (growth : ShiftComparison g b) : fixedTerm g b =O[atTop] err L := by
  obtain ⟨D,hD,hcomp⟩ := growth
  obtain ⟨N,hN⟩ := eventually_atTop.mp hcomp
  have hprice : 0 ≤ price g b := by unfold price; positivity
  have rg : (0:ℝ)<g := by exact_mod_cast hg
  apply isBigO_iff.mpr
  refine ⟨(g:ℝ)^((L:ℝ)/4)*price g b*D, eventually_atTop.mpr ⟨g*(N+2*b+3),?_⟩⟩
  intro n hn
  by_cases hd : g∣n
  · obtain ⟨q,rfl⟩ := hd
    have hh := Nat.le_of_mul_le_mul_left hn hg
    have hq : 0<q := by omega
    have rq : (1:ℝ)≤q := by exact_mod_cast hq
    have qp : (0:ℝ)<q := by exact_mod_cast hq
    have cost : ((L:ℝ)/4) ≤ colorOrder g+(depth b:ℝ)/2 := by
      rw [cost_eq hg]
      have : (L:ℝ) ≤ quarterCost g b := by exact_mod_cast drop
      linarith
    have hp := fixed_half_powers (g:=g) (b:=b) (q:=q) (by omega)
    have hparts := hN q (by omega)
    have bound : (partBound g q b (Nat.sqrt q):ℝ)*(q:ℝ)^((L:ℝ)/4) ≤ price g b*D*partitionPart 1 (g*q) := by
      calc
        _ ≤ (partBound g q b (Nat.sqrt q):ℝ)*(q:ℝ)^(colorOrder g+(depth b:ℝ)/2) :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le rq cost) (by positivity)
        _ = ((partBound g q b (Nat.sqrt q):ℝ)*(q:ℝ)^((depth b:ℝ)/2))*(q:ℝ)^colorOrder g := by
          rw [Real.rpow_add qp]; ring
        _ ≤ _ := (mul_le_mul_of_nonneg_right hp (by positivity : 0≤(q:ℝ)^colorOrder g)).trans
          (by rw [mul_assoc,mul_assoc]; exact mul_le_mul_of_nonneg_left hparts hprice)
    have tg : (q.totient:ℝ)≤(g*q).totient := by
      exact_mod_cast Nat.le_of_dvd (Nat.totient_pos.mpr (Nat.mul_pos hg hq))
        (Nat.totient_dvd_of_dvd (dvd_mul_left q g))
    have hpos : 0 ≤ err L (g*q) := by unfold err scale; positivity
    have hpos' : 0 ≤ partitionPart 1 (g*q) := by unfold partitionPart; positivity
    have compare := mul_le_mul tg bound (by positivity) (by positivity)
    simp only [fixedTerm,if_pos (dvd_mul_right g q),Nat.mul_div_cancel_left _ hg,
      Real.norm_eq_abs, abs_of_nonneg hpos,abs_of_nonneg (by positivity :
      (0:ℝ)≤(q.totient:ℝ)*partBound g q b (Nat.sqrt q))]
    unfold err scale
    rw [← mul_div_assoc, mul_one, ← mul_div_assoc, le_div_iff₀ (by positivity)]
    rw [Nat.cast_mul,Real.mul_rpow rg.le qp.le]
    unfold partitionPart at compare
    convert mul_le_mul_of_nonneg_left compare (by positivity : (0:ℝ) ≤ (g:ℝ)^((L:ℝ)/4)) using 1 <;> ring
  · simp only [fixedTerm,if_neg hd,norm_zero]
    positivity

end
end A002956.DeepTail

namespace A002956.DeepTail
open SieveRates Filter Asymptotics Finset Elementary Descent Euler LiftedParts Real
noncomputable section

/-- The logarithmic savings from the colors and the marked patterns
dominate the kernel, the small partition, and the shifted argument. -/
theorem large_exponent {n g b k : ℕ} (h : LargeReady n) (hg : 0<g)
    (hb : b<6*heights n g) (big : 3200000*k<g+b) (q : ℕ) :
    (g:ℝ)*log 4 + c*√↑(g*b) +
      (((largeArg q b (marksFor n):ℝ)-q)*t n g - g*(1/2*log (1+2/t n g)))
      ≤ (depth b:ℝ)*log ((marksFor n:ℝ)+1) - (k:ℝ)*log n := by
  have hn := h.base.pos
  have hc := c_pos
  have hl := log_nonneg (show (1:ℝ)≤n by exact_mod_cast hn)
  have h4 := log_nonneg (by norm_num : (1:ℝ)≤4)
  have hgb : (3200000:ℝ)*k ≤ (g:ℝ)+b := by exact_mod_cast big.le
  have hr : (b:ℝ) ≤ 2*(depth b:ℝ) := by
    exact_mod_cast (show b≤2*depth b by unfold depth; split <;> omega)
  have hs : √↑(g*b) ≤ (g:ℝ)+b := by
    apply sqrt_le_iff.mpr
    rw [Nat.cast_mul]
    refine ⟨by positivity,?_⟩
    nlinarith [show 0≤(g:ℝ)*b by positivity]
  have overhead : (g:ℝ)*log 4 + c*√↑(g*b) + b ≤
      (1/3200000:ℝ)*log n*(g+b) := by
    apply le_trans _ (mul_le_mul_of_nonneg_right h.absorb
      (show 0 ≤ (g:ℝ)+b by positivity))
    linarith [mul_le_mul_of_nonneg_left hs hc.le,mul_nonneg (Nat.cast_nonneg b) h4,
      Nat.cast_nonneg (α:=ℝ) g]
  have mark : (1/1680:ℝ)*log n*b ≤ (depth b:ℝ)*log ((marksFor n:ℝ)+1) := by
    linarith [mul_le_mul_of_nonneg_left (mark_saving hn) (Nat.cast_nonneg (depth b)),
      mul_le_mul_of_nonneg_right hr hl]
  have tilt := mul_le_mul_of_nonneg_left (tilt_saving h hg hb) (Nat.cast_nonneg g)
  have many := mul_le_mul_of_nonneg_right hgb hl
  linarith only [overhead,mark,tilt,many,mul_nonneg (Nat.cast_nonneg (α:=ℝ) k) hl,large_shift h hg hb q]

theorem large_pair_bound {g q b k : ℕ} (hg : 0<g) (hq : 0<q)
    (h : LargeReady (g*q)) (hb : b<6*heights (g*q) g) (big : 3200000*k<g+b) :
    (Majorant.partBound g q b (marksFor (g*q)):ℝ) ≤ Z (g*q)/(↑(g*q):ℝ)^k := by
  have spare : b+2<q := by have := height_room hg h.base; omega
  let n := g*q
  let M := marksFor n
  let s := largeArg q b M
  let U := ((s:ℝ)-q)*t n g - g*(1/2*log (1+2/t n g))
  have hn : 0<n := h.base.pos
  have hp := zpos n
  have hM : 0<(M:ℝ)+1 := by positivity
  have he : (4:ℝ)^g * Z (g*b) * exp U ≤ ((M:ℝ)+1)^depth b/(n:ℝ)^k := by
    have hh := exp_le_exp.mpr (large_exponent h hg hb big q)
    change exp ((g:ℝ)*log 4 + c*√↑(g*b) + U)
      ≤ exp ((depth b:ℝ)*log ((M:ℝ)+1) - (k:ℝ)*log n) at hh
    rw [exp_add,exp_add,exp_nat_mul,exp_log (by norm_num),exp_sub ((depth b:ℝ)*log ((M:ℝ)+1)) ((k:ℝ)*log n),exp_nat_mul _ (depth b),exp_log hM,
      exp_nat_mul,exp_log (by positivity)] at hh
    exact hh
  have hm : (Majorant.partBound g q b M:ℝ)*((M:ℝ)+1)^depth b ≤
      (4:ℝ)^g * (partitions g b:ℝ) * partitions g s := by
    exact_mod_cast large_marker (g:=g) spare M
  apply (mul_le_mul_iff_of_pos_right (pow_pos hM (depth b))).mp
  apply hm.trans
  calc
    _ ≤ (4:ℝ)^g * Z (g*b) * (Z n * exp U) :=
      mul_le_mul (mul_le_mul_of_nonneg_left (coefficient_simple hg b) (by positivity))
        (coefficient_bound hg hq s) (by positivity) (mul_nonneg (by positivity) (zpos _).le)
    _ = Z n * ((4:ℝ)^g * Z (g*b) * exp U) := by ring
    _ ≤ Z n * (((M:ℝ)+1)^depth b/(n:ℝ)^k) := mul_le_mul_of_nonneg_left he hp.le
    _ = Z n/(n:ℝ)^k * ((M:ℝ)+1)^depth b := by ring

/-- All sufficiently large omitted pairs have a common estimate before
the totient weight. No fixed-color approximation is required here. -/
theorem large_part (k : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ g ∈ n.divisors, ∀ b : ℕ, b < 6*heights n g →
      3200000*k < g+b →
      (Majorant.partBound g (n/g) b (Sparse.cutoff (1/840) n):ℝ) ≤ Z n/(n:ℝ)^k := by
  filter_upwards [large_ready] with n h
  intro g hg b hb big
  have hp := Nat.pos_of_mem_divisors hg
  obtain ⟨q,rfl⟩ := Nat.dvd_of_mem_divisors hg
  rw [Nat.mul_div_cancel_left _ hp]
  exact large_pair_bound hp (Nat.pos_of_mul_pos_left h.base.pos) h hb big

end
end A002956.DeepTail

namespace A002956.DeepTail
open Filter Asymptotics Finset Elementary Descent LiftedParts SieveRates
noncomputable section

def shortSet (L A g : ℕ) := (range (A+1)).filter (fun b => L ≤ quarterCost g b)

def finiteCost (L A n : ℕ) :=
  ∑ g ∈ Icc 1 A, ∑ b ∈ shortSet L A g, retainedBound g b n

def Far (L A n : ℕ) := ∀ g ∈ n.divisors, ∀ b : ℕ, b < 6*heights n g → A < g+b →
  (Majorant.partBound g (n/g) b (Sparse.cutoff (1/840) n):ℝ) ≤ Z n/(n:ℝ)^(L+4)

theorem omitted_pointwise {L n A : ℕ} (hr : Ready n) (hl : Far L A n) :
    Deep.omitted L (marking A) n ≤ finiteCost L A n + Z n/(n:ℝ)^(L+1) := by
  have hn := hr.pos
  let D := Deep.dropped L (Near.K (heights n))
  let z := Z n/(n:ℝ)^(L+4)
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
      _ = Z n/(n:ℝ)^(L+1) := by
        unfold z
        rw [show L+4=(L+1)+3 by omega,pow_add]
        field_simp
        ring

end
end A002956.DeepTail

namespace A002956.Deep
open Filter Asymptotics Finset Elementary Descent LiftedParts SieveRates
noncomputable section

/-- There are only finitely many pairs for which square-root marking is
needed. The cutoff grows linearly with the desired quarter-power precision. -/
def choiceM (L : ℕ) := marking (3200000*(L+4))

theorem omitted_rate (L : ℕ) :
    omitted L (choiceM L) =O[atTop] err L := by
  let A := 3200000*(L+4)
  have hh : DeepTail.finiteCost L A =O[atTop] err L := by
    apply IsBigO.sum
    intro g hg
    apply IsBigO.sum
    intro b hb
    have gp : 0<g := (mem_Icc.mp hg).1
    exact DeepTail.fixed_term_rate gp (mem_filter.mp hb).2
      (shift_compare (Euler.growth Circle.truncation) gp (argument b) _
        (by positivity) (argument_window b))
  apply IsBigO.trans _ (hh.add (z_err L))
  apply isBigO_iff.mpr
  refine ⟨1,?_⟩
  filter_upwards [ready,DeepTail.large_part (L+4)] with n hr hl
  rw [Real.norm_eq_abs,Real.norm_eq_abs,one_mul,abs_of_nonneg (by unfold omitted; positivity)]
  exact (DeepTail.omitted_pointwise (L:=L) (A:=A) hr hl).trans (le_abs_self _)

end
end A002956.Deep
