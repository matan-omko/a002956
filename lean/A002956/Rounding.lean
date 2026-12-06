import A002956.Adaptive
import A002956.Parity
import A002956.Effective

namespace A002956.Rounding
open Finset Adaptive Diagonal Real
noncomputable section

private theorem diff_int (j n : ℕ) :
    ∃ z : ℤ, diff (fun m => (partitions 1 m : ℚ)) j n = (z:ℚ) := by
  induction j generalizing n with
  | zero => exact ⟨partitions 1 n,by simp [diff]⟩
  | succ j ih =>
    obtain ⟨x,hx⟩ := ih (n+1)
    obtain ⟨y,hy⟩ := ih n
    exact ⟨x-y,by rw [diff,hx,hy,Int.cast_sub]⟩

theorem lattice {p k : ℕ} (hp : p.Prime) (hk : k+1 < p) :
    ∃ z : ℤ, partition k p = ((p-1:ℕ):ℝ) * (z:ℝ) := by
  choose z hz using fun i => Deep.denominator 1 i
  choose w hw using fun j => diff_int j p
  refine ⟨∑ j ∈ range ((k+1-1)/2+1), z j * w j,?_⟩
  rw [← table_cast,table,sum_eq_single_of_mem 1 (mem_Icc.mpr (by omega))]
  · simp only [one_dvd,if_true,Nat.div_one,Nat.totient_prime hp,hz,hw,Nat.cast_one,div_one,
      Rat.cast_mul,Rat.cast_natCast,Rat.cast_sum,Int.cast_sum,Rat.cast_intCast,Int.cast_mul]
  · intro g hg hne
    have h := mem_Icc.mp hg
    rw [if_neg (show ¬ g ∣ p by rw [Nat.dvd_prime hp]; omega)]

theorem gap {p k : ℕ} (hp : p.Prime) (hm : p % 4 = 1) (hk : k+1 < p) :
    1 ≤ |actual p - partition k p| := by
  letI : Fact p.Prime := ⟨hp⟩
  have ha := odd (p:=p) (by have := hp.two_le; omega) hm
  obtain ⟨z,hz⟩ := lattice hp hk
  rw [hz,actual]
  have ho : (a p:ℤ) % 2 = 1 := by omega
  have he : ((↑(p-1:ℕ):ℤ) * z) % 2 = 0 := by
    rw [Int.mul_emod, show (↑(p-1:ℕ):ℤ) % 2 = 0 by omega,zero_mul]; decide
  have h : (1:ℤ) ≤ |(a p:ℤ) - (↑(p-1:ℕ):ℤ) * z| := by
    change (0:ℤ) + 1 ≤ _
    apply Int.add_one_le_iff.mpr
    exact abs_pos.mpr (sub_ne_zero.mpr (by omega))
  exact_mod_cast h

/-- An anchor strictly before the p-row with tolerance below 1/p. -/
theorem tolerance {p : ℕ} (hp : 256 ≤ p) :
    scale p * (1 / (p:ℝ)^((p-2)/4)) < 1 / (p:ℝ) := by
  let r := (p-2)/4
  have hp' : (256:ℝ) ≤ p := by exact_mod_cast hp
  have pos : (0:ℝ) < p := by linarith
  have hr : (p:ℝ) ≤ 4*(r:ℝ)+5 := by exact_mod_cast (show p ≤ 4*r+5 by unfold r; omega)
  have hc : Elementary.c ≤ 3 := by
    have h : √(24:ℝ) ≤ 5 := by nlinarith [sq_sqrt (show (0:ℝ)≤24 by norm_num)]
    unfold Elementary.c
    linarith [mul_le_mul pi_lt_d2.le h (by positivity) (by norm_num)]
  have hs : 16 * √(p:ℝ) ≤ p := by
    have h : 16 ≤ √(p:ℝ) := by nlinarith [sq_sqrt pos.le,sqrt_nonneg (p:ℝ)]
    nlinarith [sq_sqrt pos.le]
  have hl : 1 ≤ log (p:ℝ) := (le_log_iff_exp_le pos).mpr (by linarith [exp_one_lt_d9])
  have hz : (p:ℝ) * Descent.Z p * p < (p:ℝ)^r := by
    apply (log_lt_log_iff (by unfold Descent.Z; positivity) (by positivity)).mp
    rw [log_mul (by unfold Descent.Z; positivity) pos.ne',log_mul pos.ne'
      (Descent.zpos _).ne',Descent.Z,log_exp,log_pow]
    nlinarith [mul_le_mul_of_nonneg_right hc (sqrt_nonneg (p:ℝ)),
      mul_nonneg (show (0:ℝ) ≤ (r:ℝ)-2 by linarith) (sub_nonneg.mpr hl)]
  have hb := Euler.coefficient_simple (g:=1) (by decide) p
  rw [one_mul] at hb
  have hs' : scale p ≤ p * Descent.Z p :=
    mul_le_mul (by exact_mod_cast Nat.totient_le p) hb (by positivity) pos.le
  rw [← mul_div_assoc,mul_one,div_lt_div_iff₀ (by positivity) pos,one_mul]
  exact (mul_le_mul_of_nonneg_right hs' pos.le).trans_lt hz

/-- Every order passing the paper's test fails nearest-integer recovery on these primes. -/
theorem obstruction {p k : ℕ} (hp : p.Prime) (hm : p % 4 = 1) (hn : 256 ≤ p)
    {F : ℕ → ℕ → ℝ} (ht : Pass F p k) (hk : p-2 ≤ k) :
    1 - 1 / (p:ℝ) < |actual p - F k p| := by
  let r := (p-2)/4
  have h := (ht r (mem_range.mpr (by unfold r; omega))).trans_lt (tolerance hn)
  have h1 := gap (k:=4*r) hp hm (by unfold r; omega)
  linarith [abs_sub_le (actual p) (F k p) (partition (4*r) p)]

theorem accepted {p k : ℕ} (hp : p.Prime) (hm : p % 4 = 1) (hn : 256 ≤ p)
    (ht : Pass partition p k) :
    1 - 1 / (p:ℝ) < |actual p - partition k p| := by
  by_cases hk : p-2 ≤ k
  · exact obstruction hp hm hn ht hk
  have h : (0:ℝ) < p := by exact_mod_cast hp.pos
  exact (sub_lt_self _ (by positivity : (0:ℝ) < 1 / p)).trans_le (gap hp hm (by omega))

theorem fails (cap : ℕ → ℕ) {p : ℕ} (hp : p.Prime) (hm : p % 4 = 1) (hn : 256 ≤ p) :
    1 - 1 / (p:ℝ) < |actual p - partition (cutoff table base cap p) p| := by
  let test := fun n k => ratTest table base n k = true
  have h0 : accepts test p 0 = true := by
    rw [accepts_iff]
    intro i hi
    have : i = 0 := by have := mem_range.mp hi; omega
    subst i
    apply (ratTest_iff _ _).mpr
    intro r hr
    have : r = 0 := by have := mem_range.mp hr; omega
    subst r
    simp [scale]; positivity
  have ht := Nat.findGreatest_spec (P:=fun k => accepts test p k = true)
    (Nat.zero_le (cap p)) h0
  exact accepted hp hm hn ((ratTest_iff _ _).mp ((accepts_iff _ _).mp ht _ (mem_range.mpr
    (Nat.lt_succ_self _))))

theorem infinitely_often (N : ℕ) :
    ∃ p > N, p.Prime ∧ p % 4 = 1 ∧ ∀ cap : ℕ → ℕ,
      1 / 2 < |actual p - partition (cutoff table base cap p) p| := by
  obtain ⟨p,hh,hp,hm⟩ := unbounded (N+256)
  refine ⟨p,by omega,hp,hm,fun cap => lt_trans ?_ (fails cap hp hm (by omega))⟩
  have h : (2:ℝ) < p := by exact_mod_cast (show 2 < p by omega)
  linarith [one_div_lt_one_div_of_lt (by norm_num : (0:ℝ)<2) h]

end
end A002956.Rounding
