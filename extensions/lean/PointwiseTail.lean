import BesselProxy
import ExplicitTail
import ProfileRates
import FiniteOptimum
import RawFloor
import Discard

/-! # Paper I. Pointwise approximation on every integer tail

The same approximation works at every sufficiently large order.
The scale is the ordinary, unadjusted tail error. No observation
design or minimax comparison is used in this argument. -/
namespace A002956.Joint
noncomputable section
open Filter Real Minimax Minimax.A002956Result PolarEnvelope
open scoped Topology

def residualOf (G : ℕ → ℝ) (s n : ℕ) : ℝ :=
  X n ^ s * (G n - ∑ k ∈ Finset.range s, coeff k n * Power.x n ^ k)

def finish (s : ℕ) : ℕ := s^(4*s)
def rate (D : ℝ) (s : ℕ) : ℝ := (D * √(log (s:ℝ)) / √(s:ℝ))^s

theorem residual_distance (G : ℕ → ℝ) (s n : ℕ) :
    |Z s n - residualOf G s n| = X n ^ s * |Power.normalized n - G n| := by
  unfold Z ArithmeticLaw.residual residualOf coeff
  rw [← mul_sub,sub_sub_sub_cancel_right,abs_mul,abs_of_nonneg
    (pow_nonneg (show 0 ≤ X n from sqrt_nonneg _) _)]

theorem rate_ge {D a : ℝ} {s : ℕ} (ha : 0 ≤ a) (hd : a ≤ D)
    (hs : 1 ≤ log (s:ℝ)) :
    (a / √(s:ℝ))^s ≤ rate D s := by
  apply pow_le_pow_left₀ (by positivity)
  exact div_le_div_of_nonneg_right
    (hd.trans (le_mul_of_one_le_right (ha.trans hd) (Real.one_le_sqrt.mpr hs))) (by positivity)

/-- Compare moment 3s with moment s when the input is past s cubed. -/
private theorem late_model {G : ℕ → ℝ} {C : ℝ} (hc : 0 < C)
    (h : ∀ s : ℕ, 0 < s → ∀ n : ℕ, 0 < n →
      X n ^ s * |Power.normalized n - G n| ≤ (C * √(s:ℝ))^s)
    {s n : ℕ} (hs : 0 < s) (hn : 0 < n) (hn' : s^3 ≤ n) :
    |Z s n - residualOf G s n| ≤
      (48 * (C * √(↑(2+1 : ℕ) : ℝ))^(2+1:ℕ) / √(s:ℝ))^s *
      ((1/48:ℝ)*√(s:ℝ))^s := by
  rw [residual_distance]
  have hx : 0 < X n := by unfold X; positivity
  have ht := profile_blocks hc.le 2 hs hn'
  rw [show (X s)^2 = √(s:ℝ) from sq_sqrt (sqrt_nonneg _)] at ht
  apply le_trans _ ht
  rw [le_div_iff₀ (by positivity : 0 < (X n)^(2*s)),mul_right_comm,← pow_add,
    show s+2*s = (2+1)*s by omega]
  exact h _ (by omega) n hn

/-- For large orders, deleting any prefix below the cubic threshold
leaves the unadjusted error exactly unchanged. -/
theorem raw_unchanged :
    ∀ᶠ s : ℕ in atTop, ∀ N : ℕ, N ≤ s^3 → raw s N = H s := by
  obtain ⟨C,hC,h⟩ := endpoint_bounds
  have hu := power_small (u:=fun s => C * X (s^3))
    (Eventually.of_forall fun s => mul_nonneg hC.le (sqrt_nonneg _)) (by
      simpa only [mul_zero,mul_left_comm C] using scale_cube.const_mul C)
  have ht := (gevrey_small hC.le).add hu
  rw [zero_add] at ht
  filter_upwards [ht.eventually_lt_const zero_lt_one,H_pos,eventually_gt_atTop 0]
    with s hs hp h0 N hN
  refine le_antisymm (csSup_le ⟨_,N,le_rfl,rfl⟩ ?_) ?_
  · rintro _ ⟨n,_,rfl⟩
    exact Z_le_H s n
  · rw [← add_div,div_lt_one hp] at hs
    have aux : H s ≤ max ((C*√(s:ℝ))^s + (C*X (s^3))^s) (raw s N) := by
      refine csSup_le (Set.range_nonempty _) ?_
      rintro _ ⟨n,rfl⟩
      rw [← abs_Z]
      rcases le_total N n with hn | hn
      · exact (Z_le_raw s hn).trans (le_max_right _ _)
      refine le_trans (abs_le.mpr ⟨?_,?_⟩) (le_max_left _ _)
      · exact (neg_le_neg (le_add_of_nonneg_right
          (pow_nonneg (mul_nonneg hC.le (sqrt_nonneg _)) _))).trans (h s h0 n).2.1
      · exact (h s h0 n).2.2.trans (add_le_add le_rfl (pow_le_pow_left₀
          (mul_nonneg hC.le (sqrt_nonneg _)) (mul_le_mul_of_nonneg_left
            (sqrt_le_sqrt (sqrt_le_sqrt (by exact_mod_cast hn.trans hN))) hC.le) _))
    exact (le_max_iff.mp aux).resolve_left (not_le_of_gt hs)

/-- Comparison with the sharp unrestricted type before the cubic cutoff. -/
theorem raw_early_root {C : ℝ} (hC : 0 ≤ C) :
    ∃ D : ℝ, 0 < D ∧ ∀ᶠ s : ℕ in atTop, ∀ N : ℕ, N ≤ s^3 →
      (C * √(s:ℝ))^s ≤ rate D s * raw s N := by
  have ht : Tendsto (fun s : ℕ => Tilt.scale s * H s ^ ((s:ℝ)⁻¹)) atTop (𝓝 L) :=
    ArithmeticLaw.sharp_uniform_type.2
  have hL := L_pos
  let D := (C+1)/(L/2)
  have hD : 0 < D := by unfold D; positivity
  refine ⟨D,hD,?_⟩
  filter_upwards [ht.eventually_const_lt (half_lt_self hL),eventually_gt_atTop 0,
    H_pos,raw_unchanged] with s hs hs0 hp hraw N hN
  let r := H s ^ ((s:ℝ)⁻¹)
  have h : C * √(s:ℝ) ≤ D * √(log (s:ℝ)) / √(s:ℝ) * r := by
    calc
      _ ≤ (C+1)*√(s:ℝ) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = D * (L/2) * √(s:ℝ) := by rw [show D * (L/2) = C+1 from
        div_mul_cancel₀ _ (by positivity : L/2 ≠ 0)]
      _ ≤ D * (Tilt.scale s * r) * √(s:ℝ) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hs.le hD.le) (by positivity)
      _ = D * √(log (s:ℝ)) * (√(s:ℝ) / s) * r := by unfold Tilt.scale; ring
      _ = _ := by rw [Real.sqrt_div_self,div_eq_mul_inv]
  have hg := pow_le_pow_left₀ (by positivity) h s
  rw [mul_pow _ r,show r^s = H s from Real.rpow_inv_natCast_pow hp.le hs0.ne'] at hg
  rw [hraw N hN]
  exact hg

/-- Any model with Gevrey-half moment bounds gives pointwise accuracy
relative to the ordinary error, uniformly over all positive tails. -/
theorem pointwise_tail {G : ℕ → ℝ} {C : ℝ} (hc : 0 < C)
    (h : ∀ s : ℕ, 0 < s → ∀ n : ℕ, 0 < n →
      X n ^ s * |Power.normalized n - G n| ≤ (C * √(s:ℝ))^s) :
    ∃ D : ℝ, 0 < D ∧ ∀ᶠ s : ℕ in atTop, ∀ N : ℕ, 0 < N →
      ∀ n : ℕ, N ≤ n →
        |Z s n - _root_.Joint.cap (residualOf G s) (coeff s) (finish s) n| ≤ rate D s * raw s N := by
  obtain ⟨D,hD,he⟩ := raw_early_root hc.le
  let A := 48 * (C * √(↑(2+1 : ℕ) : ℝ))^(2+1:ℕ)
  let B := max D (max 1 A)
  have hDB : D ≤ B := le_max_left _ _
  have hAB : A ≤ B := (le_max_right _ _).trans (le_max_right _ _)
  have h1B : 1 ≤ B := (le_max_left _ _).trans (le_max_right _ _)
  have hB := hD.trans_le hDB
  refine ⟨B,hB,?_⟩
  have hl : ∀ᶠ s : ℕ in atTop, 1 ≤ log (s:ℝ) :=
    (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop 1)
  filter_upwards [he, explicit_late_base, hl, eventually_gt_atTop 0] with
    s hb ht hs h0 N hN n hn
  have hr := raw_floor h0 N
  have hn0 := hN.trans_le hn
  have hrate : 0 ≤ rate B s := by unfold rate; positivity
  unfold _root_.Joint.cap
  split
  · by_cases hN' : N ≤ s ^ 3
    · rw [residual_distance]
      refine (h _ h0 n hn0).trans ((hb N hN').trans
        (mul_le_mul_of_nonneg_right ?_ ((abs_nonneg _).trans (Z_le_raw s hn))))
      unfold rate
      exact pow_le_pow_left₀ (by positivity)
        (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hDB (by positivity))
          (by positivity)) _
    · exact (late_model hc h h0 hn0 (by omega)).trans (mul_le_mul
        (rate_ge (a:=A) (by unfold A; positivity) hAB hs)
        (by rw [one_div,inv_mul_eq_div]; exact hr) (by positivity) hrate)
  · have hz := ht n (le_of_not_gt ‹¬ n < finish s›)
    have h1 := rate_ge zero_le_one h1B hs
    rw [one_div] at h1
    exact hz.trans (mul_le_mul h1 hr (by positivity) hrate)

/-- A single Bessel model gives this approximation unconditionally. -/
theorem bessel_pointwise_tail :
    ∃ u : ℝ, 0 < u ∧ ∀ δ : ℝ, 0 < δ → δ ≤ u →
      ∃ D : ℝ, 0 < D ∧ ∀ᶠ s : ℕ in atTop, ∀ N : ℕ, 0 < N →
        ∀ n : ℕ, N ≤ n →
          |Z s n - _root_.Joint.cap (residualOf (proxy δ) s) (coeff s) (finish s) n| ≤
            rate D s * raw s N := by
  obtain ⟨u,hu,h⟩ := proxy_bounds
  refine ⟨u,hu,fun δ hd hd' => ?_⟩
  obtain ⟨C,hc,hp⟩ := h δ hd hd'
  exact pointwise_tail hc hp

end
end A002956.Joint
