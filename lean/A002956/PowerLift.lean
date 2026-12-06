import A002956.PowerPolynomial
import A002956.PolarLeading
import A002956.PowerLocal

namespace A002956.Power
open Asymptotics Filter Topology
noncomputable section

/-- Dividing a depth-L remainder by the leading term costs precisely
the Lth power of the inverse fourth root. -/
theorem normalize_error {f : ℕ → ℝ} {L : ℕ}
    (h : (fun n => actual n - f n) =O[atTop] Deep.err L) :
    (fun n => normalized n - f n / Leading.main n) =O[atTop]
      (fun n => x n ^ L) := by
  obtain ⟨C,hC,hb⟩ := isBigO_iff'.mp h
  refine isBigO_iff.mpr ⟨C*2,?_⟩
  filter_upwards [hb,(Leading.partition_limit Circle.truncation).eventually
    (gt_mem_nhds (show (1:ℝ)<2 by norm_num))] with n hn hs
  have hx := x_pow n L
  have hp : 0 ≤ scale n / Leading.main n := by unfold scale Leading.main; positivity
  have hr : ‖scale n / Leading.main n‖ ≤ 2 := by rw [Real.norm_of_nonneg hp]; exact hs.le
  rw [Deep.err,← hx,norm_mul] at hn
  rw [normalized,← sub_div,norm_div]
  calc
    _ ≤ C*(‖scale n‖ * ‖x n ^ L‖) / ‖Leading.main n‖ :=
      div_le_div_of_nonneg_right hn (norm_nonneg _)
    _ = C*‖scale n / Leading.main n‖*‖x n ^ L‖ := by rw [norm_div]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hr hC.le) (norm_nonneg _)

theorem normalized_series (K : ℕ) :
    (fun n => normalized n - Deep.series (K+1) partitionPart n / Leading.main n) =O[atTop]
      (fun n => x n ^ (K+1)) :=
  normalize_error (Deep.expansion (K+1) (Nat.succ_pos _)).1

theorem normalized_elementary (K : ℕ) :
    (fun n => normalized n -
      Deep.series (K+1) (fun g => Deep.basis g ((K+1-g)/2)) n / Leading.main n) =O[atTop]
      (fun n => x n ^ (K+1)) :=
  normalize_error (Deep.expansion (K+1) (Nat.succ_pos _)).2

end
end A002956.Power

namespace A002956.Power
open Finset Asymptotics Filter
noncomputable section

private theorem x_order {g : ℕ} (hg : 0<g) (n : ℕ) :
    x n ^ (g-1) = 1 / (n:ℝ)^colorOrder g := by
  rw [x,div_pow,one_pow,← Real.rpow_mul_natCast (Nat.cast_nonneg n),
    Nat.cast_sub hg,Nat.cast_one,colorOrder,show (1:ℝ)/4*(g-1)=((g:ℝ)-1)/4 by ring]

private theorem x_mul {g : ℕ} (hg : 0<g) (q : ℕ) :
    1/Real.sqrt q = Real.sqrt g * x (g*q) ^ 2 := by
  have hp : (0:ℝ)<g := by exact_mod_cast hg
  rw [x,div_pow,one_pow,←Real.rpow_mul_natCast (Nat.cast_nonneg (g*q)),
    show (1:ℝ)/4*(↑(2:ℕ))=1/2 by norm_num, ← Real.sqrt_eq_rpow,Nat.cast_mul,
    Real.sqrt_mul hp.le]
  rw [←mul_div_assoc,mul_one, mul_comm (Real.sqrt g) (Real.sqrt q)]
  exact (mul_div_mul_right (1:ℝ) (Real.sqrt q) (Real.sqrt_pos.2 hp).ne').symm.trans
    (by rw [one_mul])

private theorem row_eq (P : ℕ → ℕ → ℝ) (L : ℕ) {g q : ℕ} (hg : 0<g) (hq : 0<q) :
    Deep.row L P g (g*q) / Leading.main (g*q) =
    factor g * w g (g*q) * x (g*q)^(g-1) * frozen P L g q := by
  have hn := Nat.mul_pos hg hq
  have hp : (0:ℝ)<↑(g*q:ℕ) := by exact_mod_cast hn
  rw [Leading.ratio (Deep.row L P g),Leading.unitScale, Deep.row,Deep.weight,
    w_pos_arg g hn,if_pos (dvd_mul_right g q),if_pos (dvd_mul_right g q),
    Nat.mul_div_cancel_left _ hg,x_order hg,factor,frozen]
  have hpow : (g:ℝ)^(colorOrder g+1) * (q:ℝ)^(colorOrder g+1) =
      (↑(g*q:ℕ):ℝ)^colorOrder g * ↑(g*q:ℕ) := by
    rw [←Real.mul_rpow (by positivity) (by positivity),← Nat.cast_mul,
        Real.rpow_add hp,Real.rpow_one]
  have hh := (Real.rpow_pos_of_pos hp (colorOrder g)).ne'
  rw [show ∀ u v z t r s e : ℝ, u / v * z * t * (r / s * e) =
    u * r * t * z * e / (v*s) from by intros; simp only [div_eq_mul_inv,mul_inv_rev]; ring,
    hpow]
  rw [mul_comm ((↑(g*q:ℕ):ℝ)^colorOrder g),mul_assoc _ _ (1 / _),
    mul_one_div, div_self hh]
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring

private theorem piece_eq (a : ℕ → ℕ → ℝ) (K : ℕ) {g : ℕ} (hg : 0<g) (q : ℕ) :
    piece a K g (g*q) =
    factor g * w g (g*q) * x (g*q)^(g-1) *
      ∑ j ∈ range ((K+1-g)/2+1), a g j * (1/Real.sqrt q)^j := by
  rw [piece,mul_sum,x_mul hg]
  apply sum_congr rfl
  intro j _
  rw [amplitude,pow_add,pow_mul,mul_pow]
  ring

theorem row_fit {P a : ℕ → ℕ → ℝ} {g L K : ℕ} (hg : 0<g) (hl : g≤K+1)
    (h : Fit (frozen P L g) (a g) ((K+1-g)/2)) :
    (fun n => Deep.row L P g n / Leading.main n - piece a K g n)
      =O[atTop] (fun n => x n ^ (K+1)) := by
  let d := (K+1-g)/2
  obtain ⟨D,hD,he⟩ := isBigO_iff'.mp h
  obtain ⟨N,hN⟩ := eventually_atTop.mp he
  refine isBigO_iff.mpr ⟨|factor g| * D * Real.sqrt g ^ (d+1),
    eventually_atTop.mpr ⟨g*(N+1),?_⟩⟩
  intro n hn
  by_cases hd : g ∣ n
  · obtain ⟨q,rfl⟩ := hd
    have hq := Nat.le_of_mul_le_mul_left hn hg
    have hb := hN q (by omega)
    have hp : 1 ≤ (↑(g*q:ℕ):ℝ) := by exact_mod_cast Nat.mul_pos hg (show 0<q by omega)
    have hx : 0 ≤ x (g*q) := by unfold x; positivity
    have hu : x (g*q) ≤ 1 := one_div_le_one_div_of_le one_pos
      (Real.one_le_rpow hp (by norm_num)) |>.trans (by norm_num)
    have hs : K+1 ≤ g-1 + 2*(d+1) := by unfold d; omega
    rw [row_eq P L hg (by omega),piece_eq a K hg,←mul_sub,norm_mul,norm_mul,
      norm_mul,Real.norm_eq_abs,Real.norm_eq_abs,Real.norm_of_nonneg (pow_nonneg hx _),
      Real.norm_of_nonneg (pow_nonneg hx _)]
    have hh := mul_le_mul (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (w_le g (g*q)) (abs_nonneg (factor g)))
      (pow_nonneg hx (g-1))) hb (norm_nonneg _) (by positivity)
    apply hh.trans
    rw [x_mul hg,Real.norm_of_nonneg (by positivity),mul_pow,←pow_mul]
    calc
      _ = |factor g| * D * Real.sqrt g ^ (d+1) * x (g*q)^(g-1+2*(d+1)) := by
        rw [pow_add]; unfold d; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hx hu hs) (by positivity)
  · simp only [Deep.row,Deep.weight,if_neg hd,zero_div,piece,w_of_not_dvd hd,mul_zero,
      zero_mul,sum_const_zero,sub_zero,norm_zero]
    positivity

/-- Transfer a finite collection of local expansions to a single periodic polynomial.
The row cutoff L and the requested polynomial degree K may differ. -/
theorem transfer {P a : ℕ → ℕ → ℝ} {L K : ℕ} (hl : L ≤ K+1)
    (h : ∀ g ∈ Icc 1 L, Fit (frozen P L g) (a g) ((K+1-g)/2))
    (hz : ∀ g, L<g → g≤K+1 → a g = 0) :
    (fun n => Deep.series L P n / Leading.main n - trunc (C a) K n)
      =O[atTop] (fun n => x n ^ (K+1)) := by
  have hs := IsBigO.sum (s:=Icc 1 L) fun g hg =>
    row_fit (mem_Icc.mp hg).1 ((mem_Icc.mp hg).2.trans hl) (h g hg)
  refine hs.congr_left fun n => ?_
  rw [sum_sub_distrib,Deep.series,sum_div,reindex]
  congr 1
  apply sum_subset (fun i hi => mem_Icc.mpr ⟨(mem_Icc.mp hi).1,(mem_Icc.mp hi).2.trans hl⟩)
  intro i hi he
  have hi' : L < i := by
    simp only [mem_Icc] at hi he
    omega
  simp [piece,amplitude,hz i hi' (mem_Icc.mp hi).2]

end
end A002956.Power
