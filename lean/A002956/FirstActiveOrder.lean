import A002956.ActiveJoint
import Mathlib.Analysis.Asymptotics.Theta

/-! # A nowhere-zero signed leading term, uniform in the input -/
namespace A002956.Power
open Finset Filter Asymptotics
noncomputable section

variable (b : DivisorProfile) (K : ℕ)

theorem activeProfile_ne (n : ℕ) : activeProfile b K n ≠ 0 :=
  (firstActive_spec b K n).2.1

/-- A bounded choice of order preserves uniform big-O. -/
theorem bounded_order {f g : ℕ → ℕ → ℝ} {d : ℕ → ℕ} {M : ℕ}
    (h : ∀ j, f j =O[atTop] g j) (hd : ∀ n, d n ≤ M) :
    (fun n => f (d n) n) =O[atTop] (fun n => g (d n) n) := by
  let S := range (M+1)
  choose C hC using fun j => (h j).bound
  refine isBigO_iff.mpr ⟨∑ j ∈ S, |C j|,?_⟩
  filter_upwards [(eventually_all_finset S).mpr fun j _ => hC j] with n hn
  have hj : d n ∈ S := mem_range.mpr (Nat.lt_succ_of_le (hd n))
  exact (hn _ hj).trans (mul_le_mul_of_nonneg_right
    ((le_abs_self _).trans (single_le_sum (f:=fun j => |C j|) (fun _ _ => abs_nonneg _) hj)) (norm_nonneg _))

/-- The first active degree describes every input, with one further
quarter power in the remainder. -/
theorem firstActive_expansion :
    (fun n => b.relative K n - activeProfile b K n * x n^(firstActive b K n+1))
      =O[atTop] (fun n => x n^(firstActive b K n+2)) := by
  apply (bounded_order (b.leading) (fun n => firstActive_antitone b K (one_dvd n))).congr_left
  intro n
  simp only [activeProfile, DivisorProfile.relative,firstActive_eq b K n]

/-- For an arbitrary scale the periodic leading term yields a uniform
two-sided estimate precisely when it has no zero. -/
theorem theta_iff_periodic_ne {p : ℕ} {a f u : ℕ → ℝ} (hp : 0<p)
    (ha : Function.Periodic a p) (hu : ∀ᶠ n in atTop, u n ≠ 0)
    (he : (fun n => f n - a n * u n) =o[atTop] u) :
    f =Θ[atTop] u ↔ ∀ n, a n ≠ 0 := by
  have hθ : f =Θ[atTop] u ↔ (fun n => a n * u n) =Θ[atTop] u := by
    constructor
    · intro h
      have hl := h.add_isLittleO he.neg_left
      simpa only [←Pi.neg_def,←Pi.sub_def,Pi.neg_apply,Pi.add_def,neg_sub,
        add_sub_cancel] using hl
    · intro h
      have hl := he.add_isTheta h
      simpa only [Pi.add_def,sub_add_cancel] using hl
  rw [hθ]
  constructor
  · intro h n hz
    have ht : Tendsto (fun i : ℕ => n+i*p) atTop atTop :=
      tendsto_atTop_mono (fun i => (Nat.le_mul_of_pos_right i hp).trans
        (Nat.le_add_left _ _)) tendsto_id
    obtain ⟨i,hi,hne⟩ := (ht.eventually (h.eq_zero_iff.and hu)).exists
    exact hne (hi.mp (by rw [show a (n+i*p) = a n from ha.nat_mul i n,hz,zero_mul]))
  · intro h
    have hi : Function.Periodic (fun n => (a n)⁻¹) p := fun n => congrArg Inv.inv (ha n)
    refine ⟨periodic_mul hp ha u, (periodic_mul hp hi (fun n => a n * u n)).congr_left ?_⟩
    exact fun n => inv_mul_cancel_left₀ (h n) _

/-- A nonvanishing periodic coefficient gives the exact size of a relative error. -/
theorem relative_theta {U A : ℕ → ℝ} {d : ℕ → ℕ} {p : ℕ}
    (hp : 0<p) (hper : Function.Periodic A p) (hn : ∀ n, A n ≠ 0)
    (h : (fun n => (actual n - U n) / actual n - A n * x n^(d n))
      =O[atTop] (fun n => x n^(d n+1))) :
    relError U =Θ[atTop] (fun n => x n^(d n)) := by
  have he : (fun n => (actual n-U n)/actual n) =Θ[atTop] relError U := by
    apply IsTheta.of_norm_eventuallyEq
    filter_upwards with n
    unfold relError
    rw [Real.norm_eq_abs,abs_div,abs_of_nonneg (by unfold actual; positivity : 0 ≤ actual n)]
  rw [←he.isTheta_congr_left]
  refine (theta_iff_periodic_ne hp hper ?_ (h.trans_isLittleO (moving_power_small d))).mpr hn
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  unfold x
  positivity

theorem firstActive_theta :
    relError (b.U K) =Θ[atTop] (fun n => x n^(firstActive b K n+1)) := by
  obtain ⟨p,hp,_,hper⟩ := firstActive_periodic b K
  exact relative_theta (d:=fun n => firstActive b K n+1) hp hper
    (activeProfile_ne b K) (firstActive_expansion b K)

theorem firstActive_eq_self_iff (n : ℕ) :
    firstActive b K n = K ↔ b.D K n ≠ 0 :=
  ⟨fun h => by simpa only [h] using (firstActive_spec b K n).2.1,
   fun h => le_antisymm (firstActive_le b K n le_rfl h) (firstActive_spec b K n).1⟩

end
end A002956.Power
