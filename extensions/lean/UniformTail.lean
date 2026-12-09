import UniformPaths
import Escape
import LateLimit
import SharpType

/-! Both profiles are uniform in the initial integer of the tail.
The root law itself supplies all calibration paths, even on a sparse grid. -/
namespace Tilt
noncomputable section
open Real Filter
open scoped Topology
variable {x S : ℕ → ℝ} {L : ℝ}

/-- Every fixed interval on the positive ray eventually meets the rescaled grid.
A missing interval would contradict concentration for an appropriate tilt. -/
theorem Law.hits (h : Law x S L) {t u : ℝ} (ht : 0 < t) (hu : t < u) :
    ∀ᶠ m in atTop, ∃ n, t < scale m * x n ∧ scale m * x n < u := by
  have hL := h.hL
  obtain ⟨v,hv,hv'⟩ := exists_between hu
  let a := v / (exp 1 * L)
  have ha : 0 < a := div_pos (ht.trans hv) (by positivity)
  have hid : exp 1 * a * L = v := by unfold a; field_simp; ring
  have h0 : 0 < profile L a := by unfold profile; positivity
  filter_upwards [h.focus ha ht (hid.symm ▸ hv) (hid.symm ▸ hv'),
    (h.peaks ha).eventually_const_lt h0] with m hf hp
  by_contra he
  apply (not_le.mpr hp)
  exact hf 0 le_rfl fun n hn => (he ⟨n,hn⟩).elim

/-- The first sample to cross a positive level converges to that level. -/
theorem Law.grid_limit (h : Law x S L) (t : ℝ) (ht : 0 ≤ t) :
    ∃ b : ℕ → ℕ, Tendsto (fun m => scale m * x (b m)) atTop (𝓝 t) := by
  classical
  rcases ht.eq_or_lt with he|ht
  · refine ⟨fun _ => 0, ?_⟩
    rw [← he]
    simpa using (A002956.PolarEnvelope.scale_limit.mul_const (x 0))
  let p := fun m n => t < scale m * x n
  let b (m : ℕ) := if e : ∃ n, p m n then Nat.find e else 0
  refine ⟨b,tendsto_order.mpr ⟨?_,?_⟩⟩
  · intro u hu
    filter_upwards [h.hits ht (lt_add_one t)] with m hm
    obtain ⟨n,hn,_⟩ := hm
    have e : ∃ n, p m n := ⟨n,hn⟩
    rw [show b m = Nat.find e from dif_pos e]
    exact hu.trans (Nat.find_spec e)
  intro u hu
  filter_upwards [h.hits ht hu,eventually_gt_atTop 1] with m hm h1
  obtain ⟨n,hn,hn'⟩ := hm
  have e : ∃ n, p m n := ⟨n,hn⟩
  rw [show b m = Nat.find e from dif_pos e]
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (h.mono (Nat.find_min' e hn))
    (scale_pos h1).le) hn'

theorem Law.grid_escape (h : Law x S L) {d : ℕ → ℝ} (hd : ∀ᶠ m in atTop, 0 < d m) :
    ∃ b : ℕ → ℕ, Tendsto (fun m => d m * x (b m)) atTop atTop := by
  have unb : ∀ y : ℝ, ∃ n, y ≤ x n := by
    intro y
    obtain ⟨m,⟨n,hn,_⟩,hm,hmy⟩ := ((h.hits one_pos (lt_add_one 1)).and
      ((eventually_gt_atTop 1).and ((A002956.PolarEnvelope.scale_limit.mul_const y).eventually_lt_const
        (by simp : (0:ℝ) * y < 1)))).exists
    exact ⟨n,(le_of_mul_le_mul_left (hmy.trans hn).le (scale_pos hm))⟩
  choose f hf using unb
  refine ⟨fun m => f ((m:ℝ)/d m),tendsto_atTop_mono' _ ?_ tendsto_natCast_atTop_atTop⟩
  filter_upwards [hd] with m hm
  exact (div_le_iff₀' hm).mp (hf _)

theorem Law.grid_late (h : Law x S L) (t : ℝ) (ht : 0 ≤ t) :
    ∃ b : ℕ → ℕ, Tendsto (fun m => x (b m) / w m) atTop (𝓝 t) := by
  obtain ⟨b,hb⟩ := h.grid_limit t ht
  refine ⟨b ∘ j 1,?_⟩
  have hu := (hb.comp (j_top one_pos)).div (j_scale one_pos) (by norm_num)
  rw [div_one,div_one] at hu
  refine hu.congr' ?_
  filter_upwards [(j_top one_pos).eventually (eventually_gt_atTop 1)] with m hm
  exact mul_div_mul_left _ _ (scale_pos hm).ne'

theorem curve_continuous {L : ℝ} (hL : 0 < L) : Continuous (curve L) := by
  unfold curve
  refine Continuous.if_le continuous_const (by fun_prop) continuous_id continuous_const ?_
  intro x hx
  change x = exp 1 * L at hx
  rw [hx,neg_div,div_self (by positivity),exp_neg]
  field_simp

theorem curve_atTop {L : ℝ} (hL : 0 < L) : Tendsto (curve L) atTop (𝓝 0) := by
  have h := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 ((exp 1 * L)⁻¹) (by positivity)
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (exp 1 * L)] with x hx
  rw [curve,if_neg (not_le.mpr hx),Real.rpow_one,div_eq_mul_inv]
  congr 2
  ring

theorem drift_atTop {L : ℝ} (hL : 0 < L) :
    Tendsto (fun t : ℝ => exp (1-t/(exp 1*L))) atTop (𝓝 0) := by
  have h := (Real.tendsto_exp_neg_atTop_nhds_zero.comp
    (tendsto_id.atTop_div_const (by positivity : 0 < exp 1*L))).const_mul (exp 1)
  rw [mul_zero] at h
  refine h.congr' (Eventually.of_forall fun t => ?_)
  simp only [Function.comp_apply,id_eq,sub_eq_add_neg,Real.exp_add]

theorem w_atTop : Tendsto w atTop atTop := by
  apply tendsto_atTop_mono' _ _ (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [(Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually
    (eventually_ge_atTop 1)] with m hm
  exact le_mul_of_one_le_right (by positivity) (Real.one_le_sqrt.mpr hm)


theorem Law.uniform_moving (h : Law x S L) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ m : ℕ in atTop, ∀ N : ℕ, 0 < N →
      |scale m * tail (mass x S m) N ^ ((m:ℝ)⁻¹) - curve L (scale m * x N)| < ε := by
  have hd : ∀ᶠ m in atTop, 0 < scale m :=
    (eventually_gt_atTop 1).mono fun _ hm => scale_pos hm
  have hu := uniform_of_paths (q := fun m n => scale m * x n)
    (F := fun m N => scale m * tail (mass x S m) N ^ ((m:ℝ)⁻¹))
    (fun m n => mul_nonneg (A002956.PolarEnvelope.scale_nonneg m) (h.hx n))
    h.grid_limit (h.grid_escape hd)
    (curve_continuous h.hL) (curve_atTop h.hL)
    (fun _ _ _ hn => h.moving hn) (fun _ hn => h.escape hn) ε hε
  exact hu.mono fun _ hm n _ => hm n

theorem Law.uniform_late (h : Law x S L) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ m : ℕ in atTop, ∀ N : ℕ, 0 < N →
      |tail (mass x S m) N ^ ((z m)⁻¹) - exp (1 - (x N / w m) / (exp 1 * L))| < ε := by
  have hd : ∀ᶠ m in atTop, 0 < (w m)⁻¹ :=
    (eventually_gt_atTop 1).mono fun _ hm => inv_pos.mpr (w_pos hm)
  have he : ∀ m n, x n / w m = (w m)⁻¹ * x n := fun _ _ => by rw [div_eq_mul_inv,mul_comm]
  have hu := uniform_of_paths (q := fun m n => x n / w m)
    (F := fun m N => tail (mass x S m) N ^ ((z m)⁻¹))
    (fun m n => div_nonneg (h.hx n) (by unfold w; positivity))
    h.grid_late
    (by simp_rw [he]; exact h.grid_escape hd)
    (by fun_prop) (drift_atTop h.hL)
    (fun _ ht _ hn => h.late ht hn) (fun _ hn => h.escape_log hn) ε hε
  exact hu.mono fun _ hm n _ => hm n

end
end Tilt
