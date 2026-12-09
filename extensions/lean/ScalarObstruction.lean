import BalancedRate
import DescentBound
import DivisorCost
import Excursion

/-! # Scalar data alone do not control the multiplicative crossover

Adding a constant at each degree leaves every coefficient partition and
conditional diameter unchanged. The example below realizes such a shift
by a single fixed function with Gevrey-half errors. Its cost on a moving
tail can exceed any prescribed Gevrey-half type. This is a statement
about the abstract recovery problem.
-/

namespace ScalarObstruction
noncomputable section
open Real Filter A002956 A002956.PolarEnvelope
open scoped Topology

private def w (T : ℝ) (s k : ℕ) := exp (-2*(k:ℝ)) * (T * √(k:ℝ))^s

private def u (T : ℝ) (s n k : ℕ) :=
  w T s k / (1 + T * √(k:ℝ) / X n)

def a (T : ℝ) (s : ℕ) := (-1:ℝ)^s * ∑' k, w T s k
def R (T : ℝ) (s n : ℕ) := (-1:ℝ)^s * ∑' k, u T s n k

variable {T : ℝ} (hT : 0 < T)
include hT

private theorem w_le (s k : ℕ) :
    w T s k ≤ exp (-(k:ℝ)) * (T * √(s:ℝ))^s := by
  by_cases hs : s = 0
  · simp only [w,hs,pow_zero,mul_one,exp_le_exp]; linarith [Nat.cast_nonneg (α:=ℝ) k]
  by_cases hk : k = 0
  · simp [w,hk,zero_pow hs]; positivity
  have h := ArithmeticLaw.exp_absorbed (R:=(k:ℝ)) (ξ:=1) (B:=1)
    (by positivity) (Nat.pos_of_ne_zero hs) (by norm_num) (by norm_num)
  rw [neg_one_mul,one_mul,sqrt_div (by positivity)] at h
  have he : (-2:ℝ)*k = -k + -k := by ring
  rw [w,he,exp_add,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
  apply (mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ (T*√(k:ℝ))^s)).trans_eq
  rw [← mul_pow,show √(s:ℝ) / √(k:ℝ) * (T * √(k:ℝ)) = T * √(s:ℝ) by
    have : 0 < √(k:ℝ) := by positivity
    field_simp
    ring]

private theorem w_sum (s : ℕ) : Summable (w T s) :=
  Summable.of_nonneg_of_le (fun k => by unfold w; positivity) (w_le hT s)
    (Real.summable_exp_neg_nat.mul_right _)

private theorem u_bounds (s n k : ℕ) : 0 ≤ u T s n k ∧ u T s n k ≤ w T s k := by
  unfold u w X
  exact ⟨by positivity, div_le_self (by positivity) (le_add_of_nonneg_right (by positivity))⟩

private theorem u_sum (s n : ℕ) : Summable (u T s n) :=
  Summable.of_nonneg_of_le (fun k => (u_bounds hT s n k).1)
    (fun k => (u_bounds hT s n k).2) (w_sum hT s)

theorem step (s : ℕ) {n : ℕ} (hn : 0 < n) :
    R T s n - a T s = R T (s+1) n / X n := by
  rw [R,a,R,← mul_sub,← (u_sum hT s n).tsum_sub (w_sum hT s),
    pow_succ, mul_assoc, mul_div_assoc]
  apply congrArg (fun r => (-1:ℝ)^s * r)
  rw [← tsum_mul_left,← tsum_div_const]
  apply tsum_congr
  intro k
  have hx : 0 < X n := by unfold X; positivity
  have hd : 0 < 1+T*√(k:ℝ)/X n := by positivity
  dsimp [u,w]
  rw [pow_succ]
  field_simp
  ring

/-- These residuals all come from the same function R T 0. -/
theorem expansion (s : ℕ) {n : ℕ} (hn : 0 < n) :
    R T 0 n - ∑ i ∈ Finset.range s, a T i / X n ^ i = R T s n / X n ^ s := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [Finset.sum_range_succ,← sub_sub,ih,← sub_div,step hT s hn,div_div,pow_succ']

theorem bounds :
    ∃ C : ℝ, 0 < C ∧ ∀ s : ℕ, 0 < s → ∀ n : ℕ,
      |R T s n| ≤ |a T s| ∧ |a T s| ≤ (C * √(s:ℝ))^s := by
  let M := max 1 (∑' k : ℕ, exp (-(k:ℝ)))
  have hm : 1 ≤ M := le_max_left _ _
  refine ⟨M*T, mul_pos (zero_lt_one.trans_le hm) hT,fun s hs n => ?_⟩
  rw [R,a,abs_mul,abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul,one_mul,
    abs_of_nonneg (tsum_nonneg fun k => (u_bounds hT s n k).1),
    abs_of_nonneg (tsum_nonneg fun k => by unfold w; positivity)]
  refine ⟨(u_sum hT s n).tsum_le_tsum (fun k => (u_bounds hT s n k).2) (w_sum hT s),?_⟩
  apply ((w_sum hT s).tsum_le_tsum (w_le hT s) (Real.summable_exp_neg_nat.mul_right _)).trans
  rw [tsum_mul_right,mul_assoc M,mul_pow M]
  exact mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_self_pow₀ hm hs.ne'))
    (by positivity)

theorem limit (s : ℕ) : Tendsto (fun n => R T s n - a T s) atTop (𝓝 0) := by
  obtain ⟨C,hC,h⟩ := bounds hT
  apply (tendsto_zero_iff_abs_tendsto_zero _).mpr
  change Tendsto (fun n => |R T s n - a T s|) atTop (𝓝 0)
  refine squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _)
    ?_ (ArithmeticLaw.root4_tendsto.const_div_atTop |a T (s+1)|)
  filter_upwards [eventually_gt_atTop 0] with n hn
  rw [step hT s hn,abs_div,abs_of_nonneg (show 0 ≤ X n by unfold X; positivity)]
  exact div_le_div_of_nonneg_right (h (s+1) (Nat.succ_pos _) n).1 (by unfold X; positivity)

private theorem spike {s n : ℕ} (hs : 0 < s) (hn : 0 < n) (ht : 1 ≤ T)
    (hx : X n ≤ (2:ℝ)^s) :
    2 * (T / (8 * exp 2) * √(s:ℝ))^s ≤ |R T s n - a T s| := by
  have hx' : 0 < X n := by unfold X; positivity
  have hs' : 1 ≤ T * √(s:ℝ) := one_le_mul_of_one_le_of_one_le ht
    (one_le_sqrt.mpr (by exact_mod_cast hs))
  have hl : 2 * (T / (8 * exp 2) * √(s:ℝ))^s * (2 * 2^s) ≤ w T s s := by
    let r := T / (8 * exp 2) * √(s:ℝ)
    calc
      _ = 4 * (r * 2)^s := by rw [mul_pow r]; unfold r; ring
      _ ≤ 4^s * (r * 2)^s := mul_le_mul_of_nonneg_right
        (le_self_pow₀ (by norm_num : (1:ℝ) ≤ 4) hs.ne') (by unfold r; positivity)
      _ = w T s s := by
        rw [← mul_pow,w,neg_mul,mul_comm 2 (s:ℝ),exp_neg,exp_nat_mul,← inv_pow,← mul_pow]
        congr 1
        unfold r
        ring
  have hu := (u_sum hT (s+1) n).sum_le_tsum {s} (fun k _ => (u_bounds hT _ _ k).1)
  rw [Finset.sum_singleton] at hu
  rw [step hT s hn,abs_div,abs_of_pos hx',R,abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul,
    abs_of_nonneg (tsum_nonneg fun k => (u_bounds hT _ _ k).1)]
  apply le_trans _ (div_le_div_of_nonneg_right hu hx'.le)
  rw [u,div_div,le_div_iff₀ (by positivity),show (1+T*√(s:ℝ)/X n)*X n = X n+T*√(s:ℝ)
    by rw [add_mul,one_mul,div_mul_cancel₀ _ hx'.ne']]
  have hb : X n + T*√(s:ℝ) ≤ 2 * 2^s * (T*√(s:ℝ)) := by
    have h2 : (1:ℝ) ≤ 2^s := one_le_pow₀ (by norm_num)
    linarith [mul_le_mul_of_nonneg_left hs' (by positivity : (0:ℝ) ≤ 2^s),
      mul_le_mul_of_nonneg_right h2 (by positivity : 0 ≤ T*√(s:ℝ))]
  apply (mul_le_mul_of_nonneg_left hb (by positivity)).trans
  rw [← mul_assoc,show w T (s+1) s = w T s s * (T*√(s:ℝ)) by rw [w,w,pow_succ,mul_assoc]]
  exact mul_le_mul_of_nonneg_right hl (by positivity)

/-- No scalar envelope and floor of the old target can detect these shifts.
The bound holds for every observation having arbitrarily late returns. -/
theorem obstruction {α : Type*} (W : ℕ → α) (z : ℕ → ℝ)
    (hr : ∀ i m, ∃ j, m ≤ j ∧ W i = W j) {B : ℝ}
    {s N : ℕ} (hs : 0 < s) (hN : 0 < N) (ht : 1 ≤ T)
    (hx : X N ≤ (2:ℝ)^s) (hb : ∀ n, N ≤ n → |z n| ≤ B) :
    (T / (8 * exp 2) * √(s:ℝ))^s ≤
      _root_.Joint.radius W z N +
        _root_.Joint.radius W (fun n => z n + R T s n) N := by
  obtain ⟨C,hC,h⟩ := bounds hT
  have hb' (n : ℕ) (hn : N ≤ n) : |z n + R T s n| ≤ B + |a T s| :=
    (abs_add_le _ _).trans (add_le_add (hb n hn) (h s hs n).1)
  obtain ⟨f,hf⟩ := (_root_.Joint.minimax (W:=W) hb).1
  obtain ⟨g,hg⟩ := (_root_.Joint.minimax (W:=W) hb').1
  let r := _root_.Joint.radius W z N + _root_.Joint.radius W (fun n => z n + R T s n) N
  have fit (n : ℕ) (hn : N ≤ n) : |R T s n - (g (W n) - f (W n))| ≤ r := by
    rw [show R T s n - (g (W n) - f (W n)) =
      z n + R T s n - g (W n) - (z n - f (W n)) by ring]
    exact (abs_sub _ _).trans ((add_le_add (hg n hn) (hf n hn)).trans_eq (add_comm _ _))
  have hw : _root_.Joint.Returns W (fun _ => a T s) := by
    intro i m
    obtain ⟨j,hj,he⟩ := hr i m
    exact ⟨j,hj,he,rfl⟩
  have ha : |a T s - (g (W N) - f (W N))| ≤ r :=
    _root_.Joint.profile_fit (f:=fun x => g x - f x) hw (limit hT s) fit N
  have htri := abs_sub_le (R T s N) (g (W N) - f (W N)) (a T s)
  rw [abs_sub_comm (g (W N) - f (W N)) (a T s)] at htri
  change _ ≤ r
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < 2 by norm_num)
  exact ((spike hT hs hN ht hx).trans htri).trans
    ((add_le_add (fit N le_rfl) ha).trans_eq (two_mul r).symm)

end
end ScalarObstruction
