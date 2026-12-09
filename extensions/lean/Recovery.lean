import LateLimit
import Escape
import Ratio
import LogRatio
import Floor
import FloorGrowth
import GevreyTail

/-! # Two scales of minimax approximation

The minimax radius E is defined by the canonical observations. Theorem
budget_minimax identifies it with the full design-and-decoder optimum.
The bridge below compares twice that radius with the positive term in
the expansion and also with the ordinary error before decoding. -/

namespace A002956.Joint
noncomputable section
open Filter Real Minimax PolarEnvelope
open scoped Topology

def L : ℝ := 1 / (exp 1 * √(48*(π/√6)))

theorem L_pos : 0 < L := by unfold L; positivity

/-- Supremum of the scaled error of the unadjusted polynomial on a tail. -/
def raw (m N : ℕ) := Tilt.tail (fun n => |Z m n|) N

theorem E_nonneg (m N : ℕ) : 0 ≤ E m N := by
  obtain ⟨B,hB⟩ := Z_bounded m
  obtain ⟨f,hf⟩ := (_root_.Joint.minimax (W:=observe (Design.design m))
    (X:=N) (z:=Z m) (B:=B) (fun n _ => hB n)).1
  exact (abs_nonneg _).trans (hf N le_rfl)

/-- Direct comparison on every tail. The constant is independent of the tail. -/
theorem raw_estimate : ∃ C : ℝ, 0 < C ∧ ∀ m : ℕ, 0 < m → ∀ N,
    |2 * E m N - raw m N| ≤ (C*√(m:ℝ))^m := by
  obtain ⟨C,hC,h⟩ := endpoint_bounds
  refine ⟨C,hC,fun m hm N => ?_⟩
  exact _root_.Joint.near_abs (profile_returns (Design.design_pos m) m)
    (Z_limit m) (fun n => (h m hm n).1) (fun n _ => (h m hm n).2.1)
    (fun n _ => Z_le_H m n)

/-- The upper moment, at any level of truncation and any lower cutoff. -/
def P (S : ℕ → ℝ) (m N : ℕ) := Tilt.tail (Tilt.mass X S m) N

theorem representation :
    ∃ (S : ℕ → ℝ) (C : ℝ), 0 < C ∧ Tilt.Law X S L ∧
    Tendsto (fun m => Tilt.moment X S m / H m) atTop (𝓝 1) ∧
    ∀ᶠ m : ℕ in atTop, ∀ N : ℕ,
      0 ≤ P S m N ∧ |2 * E m N - P S m N| ≤ 2*(C*√(m:ℝ))^m := by
  obtain ⟨S,C,hc,hs,_,hz⟩ := moment_bounds
  obtain ⟨hb,hr,ht⟩ := moment_type hc hs (fun m hm n => (hz m hm n).2)
  have h : Tilt.Law X S L :=
    ⟨fun _ => sqrt_nonneg _,hs,fun _ _ hle => Real.sqrt_le_sqrt
      (Real.sqrt_le_sqrt (by exact_mod_cast hle)),L_pos,hb,ht⟩
  refine ⟨S,C,hc,h,hr,?_⟩
  filter_upwards [hb,eventually_gt_atTop 0] with m hm h0
  intro N
  obtain ⟨A,hA⟩ := hm
  refine ⟨h.tail_nonnegative m N,?_⟩
  exact _root_.Joint.near_positive (profile_returns (Design.design_pos m) m)
    (Z_limit m) (fun n => (hz m h0 n).1) (fun n _ => h.nn m n)
    (fun n _ => (hz m h0 n).2) (fun n _ => hA ⟨n,rfl⟩)

theorem small_type {C : ℝ} (hC : 0 < C) :
    Tendsto (fun m : ℕ => Tilt.scale m * ((C * √(m:ℝ))^m) ^ ((m:ℝ)⁻¹)) atTop (𝓝 0) := by
  refine (PolarEnvelope.scale_small C).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with m hm
  rw [Real.pow_rpow_inv_natCast (by positivity) hm.ne']
  rfl

/-- Subcritical cutoffs leave the full multiplicative equivalent unchanged. -/
theorem half {N : ℕ → ℕ} {u : ℝ} (hu : 0 < u) (hu' : u < exp 1 * L)
    (hN : ∀ᶠ m in atTop, Tilt.scale m * X (N m) ≤ u) :
    Tendsto (fun m => E m (N m) / H m) atTop (𝓝 (1/2)) := by
  obtain ⟨S,C,hc,h,hr,he⟩ := representation
  have he' : ∀ᶠ m : ℕ in atTop,
      |2 * E m (N m) - Tilt.moment X S m| ≤ 2*(C*√(m:ℝ))^m := by
    filter_upwards [he,h.unchanged hu hu' hN] with m hme ht
    rw [← ht]
    exact (hme _).2
  have ha := (_root_.Joint.ratio_transfer L_pos (h.pos.mono fun _ hp => hp.le)
    he' h.rate (small_type hc)).1
  have hm := ha.mul hr
  rw [mul_one] at hm
  refine hm.congr' ?_
  filter_upwards [h.pos] with m hp
  exact div_mul_div_cancel₀ hp.ne'

theorem endpoint (N : ℕ) :
    Tendsto (fun m => E m N / H m) atTop (𝓝 (1/2)) := by
  have hd : 0 < exp 1 * L := mul_pos (exp_pos 1) L_pos
  obtain ⟨u,h0,hu⟩ := exists_between hd
  have ht := PolarEnvelope.scale_limit.mul_const (X N)
  rw [zero_mul] at ht
  exact half (N:=fun _ => N) h0 hu ((ht.eventually_lt_const h0).mono fun _ hi => hi.le)

end
end A002956.Joint
