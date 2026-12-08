import ArithmeticFamilies
import RowBounds
import CostToType
import WindowExtension
import EffectiveDivisor

/-! Reduction of the old type theorem and new family laws to the same rows. -/
namespace A002956.ArithmeticLaw
noncomputable section
open Real Filter Finset
open PolarEnvelope.Balanced
open scoped Topology

theorem Corrected.uniform {r a : ℕ → ℕ → ℝ} {C : ℝ} {V : ℕ → ℝ}
    (h : Corrected r a C) (hv : Tendsto V atTop atTop)
    (hs : ∀ᶠ n : ℕ in atTop, U (V n)*V n=√(n:ℝ)) :
    ∃ L K : ℝ, 0 ≤ L ∧ ∀ c : ℝ,
      PolarEnvelope.Estimates (fun m n => PolarEnvelope.X n^m * |r m n|) V (√pole) L K c := by
  obtain ⟨K,_,hu,hl⟩ := h.rows.sharp hv hs
  obtain ⟨L,hL,hest⟩ := PolarEnvelope.estimates_of_correction h.nonneg h.error hu hl
  exact ⟨L,K,hL,hest⟩

def Effective (r : ℕ → ℝ) (K : ℝ) : Prop :=
  ∃ η : ℝ, 0 < η ∧ ∀ᶠ n : ℕ in atTop, D n ≤ η * R n →
      0 < r n ∧ |log (r n) + D n| ≤ (512*K+9)*logLoss n

theorem Corrected.detail {r a : ℕ → ℕ → ℝ} {C K : ℝ} {m : ℕ → ℕ}
    (h : Corrected r a C) (ha : FineRows a K) (hm : DeepEnough C m) :
    FamilyLaw (fun n => r (m n) n) ∧ Effective (fun n => r (m n) n) K := by
  refine ⟨families (h.envelope hm), ?_⟩
  have hmp := hm.positive
  obtain ⟨b,hb,hu⟩ := hm
  apply ha.effective (r := fun n => r (m n) n) (mul_pos (log_pos (by norm_num : (1:ℝ)<2)) hb)
  filter_upwards [eventually_gt_atTop 0,hu,hmp] with n hn hd hp
  exact (h.error _ _ hp hn).trans (power_at_depth
    (show 0 < R n by unfold R; positivity) h.nonneg hd.1 hd.2)

/-- Transfer the signed result even when the mesh depends on the input. -/
theorem Corrected.transfer {r a : ℕ → ℕ → ℝ} {C K : ℝ} {m : ℕ → ℕ} {s : ℕ → ℝ}
    (h : Corrected r a C) (ha : FineRows a K) (hm : DeepEnough C m)
    {ζ : ℝ} (hz : 0 < ζ) (hs : ∀ᶠ n : ℕ in atTop, |s n - r (m n) n| ≤ exp (-ζ*R n)) :
    FamilyLaw s ∧ Effective s K := by
  refine ⟨families ((h.envelope hm).perturb R_top hz hs), ?_⟩
  have hmp := hm.positive
  obtain ⟨b,hb,hu⟩ := hm
  have hx := lt_min hz (mul_pos (log_pos (by norm_num : (1:ℝ)<2)) hb)
  let δ := min ζ (log 2*b)
  have hd : 0 < δ := hx
  apply ha.effective (r := s) (half_pos hd)
  filter_upwards [hs,hu,hmp,eventually_gt_atTop 0,
    R_top.eventually (eventually_ge_atTop (log 2 / (δ/2)))] with n hs' he hp hn hh
  have ht := (div_le_iff₀ (half_pos hd)).mp hh
  have hr : 0 < R n := by unfold R; positivity
  have hi := (h.error _ _ hp hn).trans (power_at_depth hr h.nonneg he.1 he.2)
  apply (abs_sub_le (s n) (r (m n) n) (secondary a n)).trans
  apply (add_le_add hs' hi).trans
  apply exp_pair_le
  · change -ζ * R n + _ ≤ -(δ/2)*R n
    nlinarith [mul_le_mul_of_nonneg_right (show δ ≤ ζ from min_le_left _ _) hr.le]
  · change -(log 2*b) * R n + _ ≤ -(δ/2)*R n
    nlinarith [mul_le_mul_of_nonneg_right (show δ ≤ log 2*b from min_le_right _ _) hr.le]

theorem uniform_cap {f : ℕ → ℝ} {b : ℝ} (h : ∀ᶠ n in atTop, |f n| ≤ b) :
    ∃ H : ℝ, 1 ≤ H ∧ ∀ n : ℕ, |f n| ≤ H := by
  obtain ⟨N,hN⟩ := eventually_atTop.1 h
  refine ⟨max 1 (max b (∑ i ∈ range N, |f i|)), le_max_left _ _, fun n => ?_⟩
  apply le_trans _ (le_max_right _ _)
  by_cases hn : N ≤ n
  · exact (hN n hn).trans (le_max_left _ _)
  · exact (single_le_sum (f := fun i => |f i|) (fun _ _ => abs_nonneg _)
      (mem_range.mpr (lt_of_not_ge hn))).trans (le_max_right _ _)

theorem RawRows.bounded {a : ℕ → ℕ → ℝ} (ha : RawRows a) :
    ∃ H : ℝ, 1 ≤ H ∧ ∀ n : ℕ, |secondary a n| ≤ H := by
  have he : RawContributions (secondary a) a :=
    ⟨⟨1,one_pos,Eventually.of_forall fun n => by
      unfold secondary; rw [sub_self,abs_zero]; exact (exp_pos _).le⟩,ha⟩
  obtain ⟨η,hη,h⟩ := he.envelope (1/2) (by norm_num) (by norm_num)
  apply uniform_cap (b:=2)
  filter_upwards [h, D_tendsto.eventually (eventually_ge_atTop 0)] with n hn hd
  have ht : exp (-η*√(n:ℝ)) ≤ 1 := exp_le_one_iff.mpr (by
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hη.le) (sqrt_nonneg _))
  have hu : exp (-(1-1/2)*D n) ≤ 1 := exp_le_one_iff.mpr (by linarith)
  rw [abs_le]
  constructor
  · linarith [hn.1, exp_pos (-(1+1/2)*D n)]
  · linarith [hn.2]

end
end A002956.ArithmeticLaw
