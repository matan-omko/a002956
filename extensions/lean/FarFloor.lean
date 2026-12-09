import Floor
import FloorGrowth
import FarCore
import GevreyTail
import SharpFloor

/-! # The late arithmetic regime, uniformly in budget and input

The boundary here is a sufficient condition. It does not purport to be
the first input at which the relative asymptotic holds.
-/
namespace A002956.Joint
noncomputable section
open Filter Real Minimax Minimax.A002956Result PolarEnvelope
open scoped Topology

/-- In the far tail the analytic perturbation is exponentially small
relative to the arithmetic obstruction. -/
theorem late_deviation_rate {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ D : ℝ, 1 < D ∧ ∀ᶠ s : ℕ in atTop, ∀ n : ℕ, D^s ≤ (n:ℝ) →
      |Z s n - Power.C Minimax.A002956Result.rows s n| ≤ ρ^s * sharp (s+1) := by
  obtain ⟨S,C,hc,hs,_,hz⟩ := moment_bounds
  have hm := moment_type (S:=S) hc hs (fun m hm n => (hz m hm n).2)
  obtain ⟨A,ha,hh⟩ := _root_.Joint.moments_coarse (x:=X) (fun _ => sqrt_nonneg _) hs hm.1 hm.2.2
  let u := max 1 ρ⁻¹
  have hu : 1 ≤ u := le_max_left _ _
  have hu0 : 0 < u := zero_lt_one.trans_le hu
  let B := u * max A C
  have hb : 1 ≤ B := one_le_mul_of_one_le_of_one_le hu (ha.trans (le_max_left _ _))
  have hD : 1 < 4096*B^2 := by nlinarith
  refine ⟨(4096*B^2)^4, one_lt_pow₀ hD (by norm_num), ?_⟩
  have ht : Tendsto (fun s : ℕ => 2*s) atTop atTop :=
    tendsto_atTop_mono (fun s => Nat.le_mul_of_pos_left s (by norm_num : 0 < 2)) tendsto_id
  filter_upwards [ht.eventually hh,eventually_gt_atTop 0,
    (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually (eventually_ge_atTop (192^2))]
    with s h2 hs0 hs' n hn
  have hn0 : 0 < n := by
    have : 0 < (n:ℝ) := (by positivity : 0 < ((4096*B^2)^4)^s).trans_le hn
    exact_mod_cast this
  have hx : (4096*B^2)^s ≤ X n := by
    rw [X, Real.le_sqrt (by positivity) (by positivity),
      Real.le_sqrt (by positivity) (by positivity), ← pow_mul, ← pow_mul,
      show s*(2*2) = 4*s by ring, pow_mul]
    exact hn
  have scale (j : ℕ) (hj : s ≤ j) (v a : ℝ) (ha0 : 0 ≤ a)
      (hv : 0 ≤ v) (hm : a ≤ max A C) :
      u^s * (a*v)^j ≤ (B*v)^j := by
    rw [show B*v = u * (max A C * v) by unfold B; ring,mul_pow u]
    exact mul_le_mul (pow_le_pow_right₀ hu hj)
      (pow_le_pow_left₀ (mul_nonneg ha0 hv) (mul_le_mul_of_nonneg_right hm hv) _)
      (by positivity) (by positivity)
  let d := Z s n - Power.C Minimax.A002956Result.rows s n
  have hp := _root_.Joint.far_point (s:=s) (x:=X n) (S:=u^s*S n) (d:=u^s*d)
    ((Real.le_sqrt (by norm_num) (by positivity)).mpr hs') hb hx
    (mul_nonneg (by positivity) (hs n))
  have hh1 : X n^(2*s) * (u^s*S n) ≤ (B * ((2*s:ℕ):ℝ))^(2*s) := by
    rw [mul_left_comm]
    exact (mul_le_mul_of_nonneg_left (h2 n) (by positivity : 0 ≤ u^s)).trans
      (scale _ (by omega) _ _ (zero_le_one.trans ha) (by positivity) (le_max_left _ _))
  have hh2 : |u^s*d * X n - X n^(s+1) * (u^s*S n)| ≤ (B * √((s+1:ℕ):ℝ))^(s+1) := by
    rw [show u^s*d * X n - X n^(s+1) * (u^s*S n) =
      u^s * (d * X n - X n^(s+1)*S n) by ring,abs_mul,abs_of_pos (pow_pos hu0 s)]
    unfold d
    rw [Z_step s hn0]
    exact (mul_le_mul_of_nonneg_left (hz (s+1) (Nat.succ_pos _) n).2
      (by positivity : 0 ≤ u^s)).trans (scale _ (by omega) _ _ hc.le
        (by positivity) (le_max_right _ _))
  specialize hp hh1 hh2
  rw [abs_mul,abs_of_pos (pow_pos hu0 s)] at hp
  have hur : 1/2 ≤ u * ρ :=
    (by norm_num : (1:ℝ)/2 ≤ 1).trans ((div_le_iff₀ hρ).mp (by
      rw [one_div]; exact le_max_right _ _))
  apply le_of_mul_le_mul_left _ (pow_pos hu0 s)
  rw [← mul_assoc, ← mul_pow]
  exact hp.trans (mul_le_mul (pow_le_pow_left₀ (by norm_num) hur s)
    (floor_growth hs0) (by positivity) (by positivity))

theorem late_deviation :
    ∃ D : ℝ, 1 < D ∧ ∀ᶠ s : ℕ in atTop, ∀ n : ℕ, D^s ≤ (n:ℝ) →
      |Z s n - Power.C Minimax.A002956Result.rows s n| ≤ (1/2:ℝ)^s * sharp (s+1) :=
  late_deviation_rate (by norm_num)

/-- This statement includes the precise relative error rate while allowing
an arbitrary input cutoff above the sufficient exponential threshold. -/
theorem far_floor :
    ∃ D : ℝ, 1 < D ∧ ∀ᶠ b : ℕ in atTop, ∀ N : ℕ, D^(degree b) ≤ (N:ℝ) →
      1 ≤ E (degree b) N / sharp (degree b+1) ∧
      E (degree b) N / sharp (degree b+1) ≤ 1 + (1/2:ℝ)^(degree b) := by
  obtain ⟨D,hD,hd⟩ := late_deviation
  refine ⟨D,hD,?_⟩
  filter_upwards [degree_top.eventually hd] with b hb N hN
  obtain ⟨q,hq,hper⟩ := C_periodic (degree b)
  obtain ⟨B,hB⟩ := _root_.Joint.periodic_bound hq hper
  have hc := (degree_spec b).1.trans_lt (degree_spec b).2
  have hp := sharp_pos (missing_at_jump hc)
  have hr := _root_.Joint.near_limit (X:=N)
    (profile_returns (Design.design_pos (degree b)) (degree b))
    (Z_limit (degree b)) hB (fun n hn => hb n (hN.trans (by exact_mod_cast hn)))
  rw [floor_eq hc] at hr
  refine ⟨(one_le_div hp).mpr hr.1, (div_le_iff₀ hp).mpr ?_⟩
  rw [add_mul,one_mul]
  exact hr.2

/-- Sharp information-controlled asymptotics throughout the far tail. -/
theorem far_limit :
    ∃ D : ℝ, 1 < D ∧ ∀ N : ℕ → ℕ, (∀ᶠ b in atTop, D^(degree b) ≤ (N b:ℝ)) →
      Tendsto (fun b => E (degree b) (N b) / sharp (degree b+1)) atTop (𝓝 1) := by
  obtain ⟨D,hD,hd⟩ := far_floor
  refine ⟨D,hD,fun N hN => ?_⟩
  have h := ((tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : 0 ≤ (1/2:ℝ)) (by norm_num)).comp degree_top).const_add 1
  rw [add_zero] at h
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h
    ((hd.and hN).mono fun b hb => (hb.1 (N b) hb.2).1)
    ((hd.and hN).mono fun b hb => (hb.1 (N b) hb.2).2)

end
end A002956.Joint
