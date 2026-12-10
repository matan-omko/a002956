import Recovery
import LinearType

/-! # Two lower bounds for the unadjusted error on every tail

The zero decoder is a competitor in the minimax problem. Its loss also
dominates the entire periodic coefficient, by recurrence. The latter
bound applies in every degree, including degrees without a budget jump.
-/
namespace A002956.Joint
open Filter Real Minimax Minimax.A002956Result PolarEnvelope _root_.Joint
open scoped Topology

theorem Z_le_raw (s : ℕ) {N n : ℕ} (hn : N ≤ n) : |Z s n| ≤ raw s N := by
  obtain ⟨B,hB⟩ := Z_bounded s
  refine le_csSup ⟨B,?_⟩ ⟨n,hn,rfl⟩
  rintro _ ⟨k,_,rfl⟩
  exact hB k

theorem E_le_raw (s N : ℕ) : E s N ≤ raw s N := by
  obtain ⟨B,hB⟩ := Z_bounded s
  exact (_root_.Joint.minimax (W:=observe (Design.design s)) (X:=N) (z:=Z s) (fun n _ => hB n)).2
    ⟨fun _ => 0,fun _ hn => by simpa using Z_le_raw s hn⟩

/-- Every periodic coefficient value is approached on every tail. -/
theorem coeff_le_raw (s N k : ℕ) : |Power.C Minimax.A002956Result.rows s k| ≤ raw s N := by
  obtain ⟨p,hp,hc⟩ := C_periodic s
  have h : ∀ n, N ≤ n → |Z s n - 0| ≤ raw s N := fun _ hn => by simpa using Z_le_raw s hn
  simpa only [sub_zero] using profile_fit (f := fun _ => 0) (periodic_returns hp hp hc hc)
    (Z_limit s) h k

theorem coefficientNorm_le_raw (s N : ℕ) : coefficientNorm s ≤ raw s N :=
  ciSup_le fun k => coeff_le_raw s N (k+1)

theorem linearFloor_le_raw (s N : ℕ) : linearFloor s ≤ raw s N :=
  (linearFloor_le_coefficientNorm s).trans (coefficientNorm_le_raw s N)

/-- The arithmetic obstruction holds for the raw loss even without a design. -/
theorem raw_floor_all (s N : ℕ) : (√((s+1:ℕ):ℝ) / 12)^s ≤ raw s N := by
  have h := GevreyLower.coarse s
  rw [← sqrt_eq_rpow] at h
  rw [div_pow,div_le_iff₀ (by positivity : 0 < (12:ℝ)^s),mul_comm (raw s N)]
  exact h.trans (mul_le_mul_of_nonneg_left (linearFloor_le_raw s N) (by positivity))

/-- The common normalization used for both losses in the transition theorem. -/
theorem raw_floor {s : ℕ} (hs : 0 < s) (N : ℕ) : (√(s:ℝ) / 48)^s ≤ raw s N := by
  have hs' : 0 < (s:ℝ) := by exact_mod_cast hs
  refine le_trans (pow_le_pow_left₀ (div_pos (sqrt_pos.mpr hs') (by norm_num)).le ?_ _)
    (raw_floor_all s N)
  exact div_le_div₀ (sqrt_nonneg _) (sqrt_le_sqrt (by exact_mod_cast Nat.le_succ s))
    (by norm_num) (by norm_num)

/-- In every degree the unadjusted loss tends to the full coefficient norm.
The one-step remainder bounds the excess uniformly in the degree and cutoff. -/
theorem raw_bounds (s : ℕ) {N : ℕ} (hN : 0 < N) :
    coefficientNorm s ≤ raw s N ∧ raw s N ≤ coefficientNorm s + H (s+1) / X N := by
  refine ⟨coefficientNorm_le_raw s N,csSup_le ⟨_,N,le_rfl,rfl⟩ ?_⟩
  rintro _ ⟨n,hn,rfl⟩
  have hc := coefficient_le_norm s (hN.trans_le hn)
  have ht := abs_sub_le (Z s n) (Power.C Minimax.A002956Result.rows s n) 0
  rw [sub_zero,sub_zero,add_comm] at ht
  refine ht.trans (add_le_add hc ?_)
  have hx : 0 < X N := by unfold X; positivity
  have hm : X N ≤ X n := sqrt_le_sqrt (sqrt_le_sqrt (by exact_mod_cast hn))
  apply (le_div_iff₀ hx).mpr
  apply (mul_le_mul_of_nonneg_left hm (abs_nonneg _)).trans
  rw [← abs_of_pos (hx.trans_le hm), ← abs_mul, Z_step s (hN.trans_le hn)]
  exact Z_le_H _ _

theorem raw_limit (s : ℕ) : Tendsto (raw s) atTop (𝓝 (coefficientNorm s)) := by
  have h := (ArithmeticLaw.root4_tendsto.const_div_atTop (H (s+1))).const_add (coefficientNorm s)
  rw [add_zero] at h
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h
    (Eventually.of_forall (coefficientNorm_le_raw s))
    ((eventually_gt_atTop 0).mono fun _ hn => (raw_bounds s hn).2)

end A002956.Joint
