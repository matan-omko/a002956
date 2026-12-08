import A002956.Fourier
import A002956.Euler
import A002956.CircleCoeffIntegral

namespace A002956.ColorSieve
open Real Finset
noncomputable section

lemma geom_le {r : ℝ} (hr : 0 ≤ r) (hs : r < 1) (S : ℕ) :
    (∑ k : Fin S, r^k.val) ≤ (1-r)⁻¹ := by
  rw [Fin.sum_univ_eq_sum_range (fun i => r^i),← tsum_geometric_of_lt_one hr hs]
  exact (summable_geometric_of_lt_one hr hs).sum_le_tsum _ (fun _ _ => by positivity)

/-- The first two summands already give a uniform gain. -/
lemma first_two {z : ℂ} (h : ‖z‖ < 1) :
    ‖1 + z‖ ≤ 1 + ‖z‖ - (‖z‖ - z.re)/2 := by
  have he : ‖1+z‖^2 = 1 + ‖z‖^2 + 2*z.re := by
    rw [Complex.sq_norm,Complex.normSq_add,Complex.normSq_eq_norm_sq z]
    simp
  have ha := norm_add_le (1:ℂ) z
  rw [norm_one] at ha
  have hb : 0 ≤ (1+‖z‖-‖1+z‖)*(4-(1+‖z‖+‖1+z‖)) :=
    mul_nonneg (by linarith) (by linarith)
  nlinarith

lemma gain {z : ℂ} (h : ‖z‖ < 1) {S : ℕ} (hs : 0 < S) :
    ‖∑ k : Fin (S+1), z^k.val‖ ≤
      (1-‖z‖)⁻¹ * exp (-((1-‖z‖)*(‖z‖ - z.re)/2)) := by
  obtain ⟨a,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hs.ne'
  have hh : (∑ k : Fin (a+1+1), z^k.val) = 1 + z + z^2 * (∑ k : Fin a, z^k.val) := by
    simp only [Fin.sum_univ_eq_sum_range (fun i => z^i)]
    rw [show a+1+1=2+a by omega,sum_range_add (fun i => z^i) 2 a]; simp [Finset.sum_range_succ,pow_add,mul_sum]
  have hd : 0 < 1-‖z‖ := by linarith
  rw [hh]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul,norm_pow]
  have ht := (norm_sum_le (univ : Finset (Fin a)) (fun k => z^k.val))
  simp only [norm_pow] at ht
  calc
    _ ≤ (1+‖z‖-(‖z‖-z.re)/2) + ‖z‖^2 * (1-‖z‖)⁻¹ :=
      add_le_add (first_two h) (mul_le_mul_of_nonneg_left
        (ht.trans (geom_le (norm_nonneg _) h a)) (sq_nonneg _))
    _ = (1-‖z‖)⁻¹ * (-((1-‖z‖)*(‖z‖ - z.re)/2) + 1) := by field_simp;ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) (by positivity)

/-- A finite coefficient can be bounded on any circle. -/
lemma circle_coef {α : Type*} (S : Finset α) (m : ℕ) (w : α → ℕ) (f : α → ℂ)
    {r D : ℝ} (hr : 0 < r)
    (h : ∀ z : ℂ, ‖z‖ = r → ‖∑ a ∈ S, f a * z^(w a)‖ ≤ D) :
    ‖∑ a ∈ S, if w a = m then f a else 0‖ * r^m ≤ D := by
  let F (a : α) (θ : ℝ) := f a * (r:ℂ)^w a * Circle.wave 0 m (w a) θ
  have hi : (∫ θ in -π..π, ∑ a ∈ S, F a θ) =
      (∑ a ∈ S, if w a = m then f a else 0) * (r:ℂ)^m * (2*π) := by
    rw [intervalIntegral.integral_finset_sum]
    · rw [sum_mul,sum_mul]
      refine sum_congr rfl fun a _ => ?_
      unfold F
      rw [intervalIntegral.integral_const_mul,Circle.wave_integral]
      split <;> simp_all only [zero_mul,mul_zero]
    · intro a _
      exact (by unfold F Circle.wave; fun_prop : Continuous _).intervalIntegrable _ _
  have hu : ‖∫ θ in -π..π, ∑ a ∈ S, F a θ‖ ≤ D * |π - -π| := by
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro θ _
    let z := (r:ℂ) * Complex.exp ((-θ:ℝ)*Complex.I)
    have hz : ‖z‖ = r := by
      unfold z
      rw [norm_mul,Complex.norm_exp_ofReal_mul_I,mul_one,
        Complex.norm_real,Real.norm_of_nonneg hr.le]
    have he : ∑ a ∈ S, F a θ =
        Complex.exp (((m:ℝ)*θ:ℝ)*Complex.I) * ∑ a ∈ S, f a * z^(w a) := by
      rw [mul_sum]
      apply sum_congr rfl
      intro a _
      unfold F Circle.wave z
      rw [mul_pow,← Complex.exp_nat_mul,show ∀ A B C D : ℂ,
        A*(B*(C*D))=B*C*(A*D) by intros; ring,← Complex.exp_add]
      push_cast
      ring_nf
    rw [he,norm_mul,Complex.norm_exp_ofReal_mul_I,one_mul]
    exact h z hz
  rw [hi,norm_mul,norm_mul,norm_pow,Complex.norm_real,Real.norm_of_nonneg hr.le,
    show (2:ℂ)*π = ((2*π:ℝ):ℂ) by push_cast;ring,Complex.norm_real,
    Real.norm_of_nonneg (by positivity),show π - -π = 2*π by ring,abs_of_pos (by positivity)] at hu
  exact le_of_mul_le_mul_right hu (by positivity)

end
end A002956.ColorSieve
