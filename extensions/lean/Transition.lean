import Recovery
import UniversalRoot
import UniversalLog
import FarFloor
import DesignStrict

/-! # Uniform joint minimax laws

Here m indexes the first unresolved degree and N is the first allowed
integer. The observation budget b enters only through degree b. Both
error estimates hold simultaneously for all positive N. -/
namespace A002956.Joint
noncomputable section
open Real Filter Minimax PolarEnvelope
open scoped Topology

def leadingCurve (m N : ℕ) := Tilt.curve L (Tilt.scale m * X N)
def loss (m N : ℕ) := (X N / Tilt.w m) / (exp 1 * L)
def exponent (m N : ℕ) := max (1/2 : ℝ) (1 - loss m N)

theorem loss_nonneg (m N : ℕ) : 0 ≤ loss m N := by
  have hL := L_pos
  unfold loss Tilt.w X
  positivity

theorem first_uniform (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ m : ℕ in atTop, ∀ N : ℕ, 0 < N →
      |Tilt.scale m * (E m N) ^ ((m:ℝ)⁻¹) - leadingCurve m N| < ε := by
  obtain ⟨S,C,hc,h,_,he⟩ := representation
  exact h.uniform_root (E:=E) (B:=fun m => (C*√(m:ℝ))^m) le_rfl
    (Eventually.of_forall fun _ => by positivity) (small_type hc)
    (he.mono fun m hm N _ => ⟨E_nonneg _ _,(hm N).2⟩) ε hε

theorem budget_lower (b : ℕ) {N : ℕ} (hN : 0 < N) :
    ((1/48:ℝ) * √(degree b:ℝ))^(degree b) ≤ E (degree b) N := by
  have hj := (degree_spec b).1.trans_lt (degree_spec b).2
  rw [one_div,inv_mul_eq_div]
  exact (floor_growth (degree_pos b)).trans (floor_bound hj hN).1

theorem second_root_uniform (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ b : ℕ in atTop, ∀ N : ℕ, 0 < N →
      |E (degree b) N ^ ((Tilt.z (degree b))⁻¹) - exp (exponent (degree b) N)| < ε := by
  obtain ⟨S,C,hc,h,_,he⟩ := representation
  have hl : map degree atTop ≤ (atTop : Filter ℕ) := degree_top
  have hlo : ∀ᶠ s : ℕ in map degree atTop, ∀ N : ℕ, 0 < N →
      ((1/48:ℝ) * √(s:ℝ))^s ≤ E s N := by
    rw [eventually_map]
    exact Eventually.of_forall fun b _ hN => budget_lower b hN
  have ht := h.uniform_transfer (E:=E) (B:=fun m => (C*√(m:ℝ))^m)
    (F:=fun m => ((1/48:ℝ)*√(m:ℝ))^m) hl (exp_pos (1/2))
    (Eventually.of_forall fun _ => by constructor <;> positivity)
    ((_root_.Joint.gevrey_log_root hc).mono_left hl)
    ((_root_.Joint.gevrey_log_root (by norm_num : (0:ℝ)<1/48)).mono_left hl)
    (((he.filter_mono hl).and hlo).mono fun _ hm N hn => ⟨hm.2 N hn,(hm.1 N).2⟩) ε hε
  rw [eventually_map] at ht
  filter_upwards [ht] with b hb
  intro N hn
  rw [exponent,exp_monotone.map_max]
  exact hb _ hn

private theorem log_close {a b : ℝ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    |log a - log b| ≤ |a-b| := by
  have lemma1 : ∀ x y : ℝ, 1 ≤ x → 1 ≤ y → log x - log y ≤ |x-y| := by
    intro x y hx hy
    have hx' : 0 < x := by linarith
    have hy' : 0 < y := by linarith
    rcases le_total x y with h|h
    · exact (sub_nonpos.mpr (log_le_log hx' h)).trans (abs_nonneg _)
    rw [← log_div hx'.ne' hy'.ne',abs_of_nonneg (sub_nonneg.mpr h)]
    refine (log_le_sub_one_of_pos (div_pos hx' hy')).trans ?_
    rw [sub_le_iff_le_add,div_le_iff₀ hy']
    nlinarith [mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr hy)]
  exact abs_le.mpr ⟨by linarith [lemma1 b a hb ha, abs_sub_comm a b],lemma1 a b ha hb⟩

/-- Uniform logarithmic transition, including equality of the two scales. -/
theorem second_uniform (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ b : ℕ in atTop, ∀ N : ℕ, 0 < N →
      |log (E (degree b) N) / Tilt.z (degree b) - exponent (degree b) N| < ε := by
  have ha : 0 < exp (1/2) - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr (by norm_num))
  filter_upwards [second_root_uniform (min ε (exp (1/2)-1)) (lt_min hε ha)]
    with b hb
  intro N hn
  have hu := hb N hn
  have hlow : exp (1/2) ≤ exp (exponent (degree b) N) :=
    exp_monotone (le_max_left _ _)
  have hp : 0 < E (degree b) N := lt_of_lt_of_le
    (by have := degree_pos b; positivity) (budget_lower b hn)
  have hm : 1 ≤ E (degree b) N ^ ((Tilt.z (degree b))⁻¹) := by
    linarith [(abs_lt.mp (lt_min_iff.mp hu).2).1]
  have hh := (log_close hm (by linarith : 1 ≤ exp (exponent (degree b) N))).trans_lt
    (lt_min_iff.mp hu).1
  rw [Real.log_rpow hp,log_exp,inv_mul_eq_div] at hh
  exact hh

theorem joint_uniform (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ b : ℕ in atTop, ∀ N : ℕ, 0 < N →
      |Tilt.scale (degree b) * E (degree b) N ^ ((degree b:ℝ)⁻¹) -
        leadingCurve (degree b) N| < ε ∧
      |log (E (degree b) N) / Tilt.z (degree b) - exponent (degree b) N| < ε := by
  filter_upwards [degree_top.eventually (first_uniform ε hε),second_uniform ε hε]
    with b hb hb' using fun n hn => ⟨hb n hn,hb' n hn⟩
end
end A002956.Joint
