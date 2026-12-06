import A002956.DeepTail
import Mathlib.Data.Real.Pi.Bounds
import Mathlib.Data.Complex.ExponentialBounds

namespace A002956.Trim
open Real Elementary Descent Euler LiftedParts SieveRates
noncomputable section

theorem c_tight : c ≤ 2566/1000 := by
    have h49 : √(24:ℝ) ≤ 49/10 := by nlinarith [sq_sqrt (by norm_num : (0:ℝ)≤24)]
    unfold c
    linarith [mul_le_mul pi_lt_d4.le h49 (sqrt_nonneg _) (by norm_num)]

structure PairReady (n : ℕ) : Prop where
  base : SieveRates.Ready n
  room : 162*c*R n*(n:ℝ)^(1/800000:ℝ) ≤ √n
  absorb : 219/100 ≤ (1/1600000-1/5900000:ℝ)*log n

theorem small_tilt {n g b : ℕ} (h : PairReady n) (hg : 0<g) (hb : b<6*heights n g) :
    6*(n:ℝ)^(1/800000:ℝ)*(b+1)*t n g ≤ 1/9 := by
  have hc := c_pos
  have hn := h.base.pos
  have hi : (g:ℝ)*((b:ℝ)+1) ≤ 6*R n := by
    have he : (g:ℝ)*((b:ℝ)+1) ≤ g*(6*(heights n g:ℝ)) := by
      exact_mod_cast Nat.mul_le_mul_left g (show b+1 ≤ 6*heights n g from hb)
    linarith [(height_range hg n).1]
  rw [t,← mul_div_assoc,div_le_iff₀ (by positivity)]
  linarith only [h.room, mul_le_mul_of_nonneg_left hi
    (by positivity : (0:ℝ)≤27*c*(n:ℝ)^(1/800000:ℝ))]

theorem tilt_saving {n g b : ℕ} (h : PairReady n) (hg : 0<g) (hb : b<6*heights n g) :
    (1/800000:ℝ)*log n ≤ log (1+2/t n g) := by
  have hn := h.base.pos
  have ht := t_pos hn hg
  have hx := small_tilt h hg hb
  rw [← log_rpow (by positivity : (0:ℝ)<n)]
  apply log_le_log (by positivity)
  apply le_trans _ (le_add_of_nonneg_left (by norm_num : (0:ℝ)≤1))
  rw [le_div_iff₀ ht]
  linarith [show 0≤(n:ℝ)^(1/800000:ℝ)*b*t n g by positivity]

theorem large_shift {n g b : ℕ} (h : PairReady n) (hg : 0<g) (hb : b<6*heights n g)
    (q : ℕ) : ((largeArg q b (marksFor n):ℝ)-q)*t n g ≤ 1/9*b := by
  have hn := h.base.pos
  apply (mul_le_mul_of_nonneg_right (large_arg_bound hn) (t_pos hn hg).le).trans
  simpa only [mul_right_comm _ (b:ℝ) (t n g),one_mul] using
    (mul_le_mul_of_nonneg_right (small_tilt h hg hb) (Nat.cast_nonneg b))

/-- The logarithmic savings from the colors and the marked patterns
dominate the kernel, the small partition, and the shifted argument. -/
theorem large_exponent {n g b k : ℕ} (h : PairReady n) (hg : 0<g)
    (hb : b<6*heights n g) (big : 5900000*k<g+b) (q : ℕ) :
    (g:ℝ)*log 4 + c*√↑(g*b) +
      (((largeArg q b (marksFor n):ℝ)-q)*t n g - g*(1/2*log (1+2/t n g)))
      ≤ (depth b:ℝ)*log ((marksFor n:ℝ)+1) - (k:ℝ)*log n := by
  have hn := h.base.pos
  have hc := c_pos
  have hl := log_nonneg (show (1:ℝ)≤n by exact_mod_cast hn)
  have h4 := log_nonneg (by norm_num : (1:ℝ)≤4)
  have hgb : (5900000:ℝ)*k ≤ (g:ℝ)+b := by exact_mod_cast big.le
  have hr : (b:ℝ) ≤ 2*(depth b:ℝ) := by
    exact_mod_cast (show b≤2*depth b by unfold depth; split <;> omega)
  have hs : √↑(g*b) ≤ (31/100)*(g:ℝ)+(81/100)*(b:ℝ) := by
    apply sqrt_le_iff.mpr
    rw [Nat.cast_mul]
    refine ⟨by positivity,?_⟩
    nlinarith [sq_nonneg (31/100*(g:ℝ)-81/100*b),show 0 ≤ (g:ℝ)*b by positivity]
  have hcl := c_tight
  have hlog : log 4 ≤ 13863/10000 := by
    rw [show (4:ℝ)=2^2 by norm_num,log_pow]
    push_cast
    linarith [log_two_lt_d9]
  have overhead : (g:ℝ)*log 4 + c*√↑(g*b) + 1/9*b ≤
      (1/1600000-1/5900000:ℝ)*log n*(g+b) := by
    apply le_trans _ (mul_le_mul_of_nonneg_right h.absorb
      (show 0 ≤ (g:ℝ)+b by positivity))
    linarith only [mul_le_mul hcl hs (sqrt_nonneg _) (by norm_num),
      mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg g),Nat.cast_nonneg (α:=ℝ) b,Nat.cast_nonneg (α:=ℝ) g]
  have mark : (1/1600000:ℝ)*log n*b ≤ (depth b:ℝ)*log ((marksFor n:ℝ)+1) := by
    linarith [mul_le_mul_of_nonneg_left (mark_saving hn) (Nat.cast_nonneg (depth b)),
      mul_le_mul_of_nonneg_right hr hl]
  have tilt := mul_le_mul_of_nonneg_left (tilt_saving h hg hb) (Nat.cast_nonneg g)
  have many := mul_le_mul_of_nonneg_right hgb hl
  linarith only [overhead,mark,tilt,many,large_shift h hg hb q]

theorem large_pair_bound {g q b k : ℕ} (hg : 0<g) (hq : 0<q)
    (h : PairReady (g*q)) (hb : b<6*heights (g*q) g) (big : 5900000*k<g+b) :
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

end
end A002956.Trim
