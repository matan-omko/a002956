import A002956.IndividualAlgebra
import A002956.Lindemann
import A002956.DefectSeriesParity

namespace A002956.Power
open Finset Specialize
noncomputable section
namespace Specialize

theorem low_ne {a : ℕ → ℕ → ℝ} (ha : Local a) {g : ℕ} (hg : 0<g)
    (ho : ¬ Odd g) (d : ℕ) : mix g d (raw g d 0 1 d) ≠ 0 := by
  have hc : (Deep.coeff g 0:ℝ) ≠ 0 := by
    have h := ha.diagonal_pos (g-1)
    rw [ha.diagonal,Nat.sub_add_cancel hg] at h
    intro he
    simp [he] at h
  have hw : Watson.coefficient g d ≠ 0 := fun h => ho ((AllColors.coefficient_zero_iff g d).mp h).1
  have he (i s : ℕ) : delta (raw g d 0 1 d) i s =
      if i = 0 then Watson.coefficient g d * d.factorial else 0 := by
    induction i generalizing s with
    | zero => exact raw_low g d s
    | succ i ih => rw [delta,ih,ih,sub_self,if_neg (Nat.succ_ne_zero i)]
  simp only [mix,he,mul_ite,mul_zero,sum_ite_eq',mem_range,Nat.succ_pos,if_true]
  exact mul_ne_zero hc (mul_ne_zero hw (by positivity))

theorem high_ne {g : ℕ} (hg : 0<g) (ho : Odd g) (d : ℕ) :
    mix g d (raw g d 1 0 d) ≠ 0 := by
  rw [show raw g d 1 0 d = fun s : ℕ => ((24*(s:ℝ)-g)/48)^d from funext (raw_high g d)]
  exact Deep.top_nonzero hg ho d

/-- At a single degree all eligible rows use the same parameter. -/
def axis (g : ℕ) := if Odd g then Real.pi⁻¹ else Real.pi

theorem axis_transcendental (g : ℕ) : Transcendental ℚ (axis g) := by
  unfold axis
  split
  · intro h; exact Real.transcendental_pi_rat (by simpa using h.inv)
  · exact Real.transcendental_pi_rat

theorem Rel.dilate {t u : ℝ} (ht : 0<t) (hu : IsAlgebraic ℚ (u/t)) : Rel t u 0 := by
  have h := (Rel.alg t hu).mul (Rel.param t)
  rwa [div_mul_cancel₀ _ ht.ne',mul_zero] at h

theorem pole_of_spec {a : ℕ → ℕ → ℝ} (ha : Local a) {g : ℕ} (hg : 0 < g) (d : ℕ)
    {t u l r : ℝ} (ht : 0<t) (hu : 0<u) (halg : IsAlgebraic ℚ (u/t))
    (hl : Rel t (lam g * u) l) (hr : Rel t (u / lam g) r)
    (hne : mix g d (raw g d l r d) ≠ 0) : Pole t d (amplitude a g d) := by
  have hj (s : ℕ) := model_jet hl hr g d s d
  have hrel : Rel t (mix g d (raw g d (lam g*u) (u/lam g) d)) (mix g d (raw g d l r d)) :=
    mix_spec g d (fun s => (hj s).spec d le_rfl)
  let A := factor g * Leading.amplitude g * ((u/t)⁻¹)^d / d.factorial * (Real.sqrt g)^d
  have hp : 0<A := by
    unfold A factor Leading.K Leading.amplitude Elementary.lead Elementary.H
    positivity
  have hA : IsAlgebraic ℚ A := by
    unfold A
    rw [div_eq_mul_inv _ (d.factorial:ℝ)]
    exact ((((factor_alg g).mul (amplitude_alg g)).mul (halg.inv.pow _)).mul
      (isAlgebraic_nat _).inv).mul ((sqrt_alg (isAlgebraic_nat _) (by positivity)).pow _)
  have he : amplitude a g d * t^d = A * mix g d (raw g d (lam g*u) (u/lam g) d) := by
    rw [amplitude,identify ha hg d hu (fun s => (hj s).left)]
    unfold A
    rw [inv_div,div_pow,inv_pow]
    ring
  exact ⟨_,mul_ne_zero hp.ne' hne,by rw [he]; exact (Rel.alg t hA).mul hrel⟩

theorem amplitude_pole {a : ℕ → ℕ → ℝ} (ha : Local a) {g : ℕ} (hg : 0 < g) (d : ℕ) :
    Pole (axis g) d (amplitude a g d) := by
  have hp := lam_pos hg
  unfold axis
  split
  · next ho =>
    have hi : IsAlgebraic ℚ ((lam g)⁻¹/Real.pi⁻¹) := by
      rw [inv_div_inv]; simpa only [inv_div] using (lam_ratio_alg g).inv
    have hx := Rel.dilate (inv_pos.mpr Real.pi_pos) hi
    exact pole_of_spec ha hg d (inv_pos.mpr Real.pi_pos) (inv_pos.mpr hp) hi
      (by simpa [hp.ne'] using Rel.one Real.pi⁻¹)
      (by rw [div_eq_mul_inv]; simpa only [zero_mul] using hx.mul hx) (high_ne hg ho d)
  · next ho =>
    have hx := Rel.dilate Real.pi_pos (lam_ratio_alg g)
    exact pole_of_spec ha hg d Real.pi_pos hp (lam_ratio_alg g)
      (by simpa only [zero_mul] using hx.mul hx)
      (by simpa [hp.ne'] using Rel.one Real.pi) (low_ne ha hg ho d)

theorem w_alg (g n : ℕ) : IsAlgebraic ℚ (w g n) := by
  unfold w
  split_ifs
  · rw [one_div]; exact (isAlgebraic_nat _).inv
  · rw [div_eq_mul_inv]; exact (isAlgebraic_nat _).mul (isAlgebraic_nat _).inv
  · exact isAlgebraic_zero

end Specialize

/-- Over the real algebraic numbers, the amplitudes on each fixed
anti-diagonal are linearly independent. -/
theorem Local.individual_independent {a : ℕ → ℕ → ℝ} (ha : Local a)
    (k : ℕ) (v : ℕ → ℝ) (hv : ∀ g, IsAlgebraic ℚ (v g)) :
    (∑ g ∈ Icc 1 (k+1), weight a k g * v g) = 0 ↔
      ∀ g ∈ Icc 1 (k+1), (k+1-g)%2 = 0 → v g = 0 := by
  let s := (Icc 1 (k+1)).filter (fun g => (k+1-g)%2 = 0 ∧ v g ≠ 0)
  have he : (∑ g ∈ s, weight a k g * v g) = ∑ g ∈ Icc 1 (k+1), weight a k g * v g := by
    apply sum_filter_of_ne
    intro g _ h
    simp only [weight] at h
    split_ifs at h
    · exact ⟨by assumption,right_ne_zero_of_mul h⟩
    · simp at h
  constructor
  · intro hz i hi hpar
    by_contra hne
    have hs : s.Nonempty := ⟨i,mem_filter.mpr ⟨hi,hpar,hne⟩⟩
    have hi' : Set.InjOn (fun g => (k+1-g)/2) ↑s := by
      intro g hg j hj heq
      simp only [s,mem_coe,mem_filter,mem_Icc] at hg hj
      dsimp only at heq
      omega
    apply Pole.sum_ne (axis_transcendental (k+1)) hs hi' _ (he.trans hz)
    intro g hg
    obtain ⟨hm,hp,hn⟩ := mem_filter.mp hg
    obtain ⟨hg0,hgk⟩ := mem_Icc.mp hm
    have ho : Odd g ↔ Odd (k+1) := by rw [Nat.odd_iff,Nat.odd_iff]; omega
    have hx := amplitude_pole ha hg0 ((k+1-g)/2)
    rw [show axis g = axis (k+1) by simp only [axis,ho]] at hx
    rw [weight,if_pos hp]
    exact hx.scale (hv g) hn
  · intro h
    apply sum_eq_zero
    intro g hg
    by_cases hp : (k+1-g)%2 = 0
    · rw [h g hg hp,mul_zero]
    · rw [weight,if_neg hp,zero_mul]

/-- A single coefficient distinguishes exactly the weights that parity permits. -/
theorem Local.individual_eq_iff {a : ℕ → ℕ → ℝ} (ha : Local a) (k n m : ℕ) :
    C a k n = C a k m ↔
      ∀ g ∈ Icc 1 (k+1), (k+1-g)%2 = 0 → w g n = w g m := by
  simpa only [C,mul_sub,sum_sub_distrib,sub_eq_zero] using
    ha.individual_independent k (fun g => w g n - w g m) (fun g => (w_alg g n).sub (w_alg g m))

end
end A002956.Power
