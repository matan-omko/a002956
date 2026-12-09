import Recovery
import ScalarObstruction
import FarCore

/-! A second target built from the cyclic count. The two targets have the
same positive term and the same arithmetic coefficient diameters, whereas
their optimal radii at the cutoffs 16^s differ by at least a factor 2^s. -/

namespace A002956.Joint
noncomputable section
open Real Filter PolarEnvelope
open scoped Topology

private theorem scale_sixteen (s : ℕ) : X (16^s) = (2:ℝ)^s := by
  have he : (16:ℝ)^s = (((2:ℝ)^s)^2)^2 := by
    rw [← pow_mul,← pow_mul,show s*(2*2) = 4*s by ring,pow_mul]
    norm_num
  rw [X,Nat.cast_pow,Nat.cast_ofNat,he,sqrt_sq (by positivity),sqrt_sq (by positivity)]

private theorem scalar_tail {S : ℕ → ℝ} {A : ℝ} (ha : 1 ≤ A)
    (hm : ∀ᶠ j : ℕ in atTop, ∀ n, X n ^ j * S n ≤ (A * j)^j) :
    ∀ᶠ s : ℕ in atTop, ∀ n : ℕ, 16^s ≤ n → X n ^ s * S n ≤ 1 := by
  have ht : Tendsto (fun s : ℕ => 2*s) atTop atTop :=
    tendsto_atTop_mono (fun s => Nat.le_mul_of_pos_left s (by norm_num : 0 < 2)) tendsto_id
  have h := (tendsto_pow_const_div_const_pow_of_one_lt 2
    (by norm_num : (1:ℝ) < 2)).const_mul ((2*A)^2)
  rw [mul_zero] at h
  filter_upwards [ht.eventually hm,h.eventually_lt_const zero_lt_one] with s hm' hs n hn
  have hA : 0 < A := zero_lt_one.trans_le ha
  have hx : (2:ℝ)^s ≤ X n := by
    rw [← scale_sixteen, X, X]
    exact sqrt_le_sqrt (sqrt_le_sqrt (by exact_mod_cast hn))
  have hx0 : 0 < X n := lt_of_lt_of_le (by positivity) hx
  have hq : (A * ((2*s:ℕ):ℝ))^2 ≤ X n := by
    apply le_trans _ hx
    rw [← mul_div_assoc, div_lt_one (by positivity)] at hs
    push_cast
    exact le_of_eq_of_le (by ring : (A * (2 * (s:ℝ)))^2 = (2*A)^2 * (s:ℝ)^2) hs.le
  have ham := hm' n
  rw [show X n^(2*s) * S n = X n^s * (X n^s*S n) by rw [two_mul,pow_add,mul_assoc],
    pow_mul] at ham
  apply le_of_mul_le_mul_left _ (by positivity : 0 < X n^s)
  rw [mul_one]
  exact ham.trans (pow_le_pow_left₀ (by positivity) hq s)

private theorem scalar_compare {α : Type*} (W : ℕ → α) (z p : ℕ → ℝ)
    (hr : ∀ i m, ∃ j, m ≤ j ∧ W i = W j) {C T : ℝ} {s : ℕ}
    (hs : 0 < s) (hc : 1 ≤ C) (ht : 1 ≤ T) (he : T / (8*exp 2) = 8*C)
    (hp : ∀ n, 16^s ≤ n → 0 ≤ p n ∧ p n ≤ 1)
    (hz : ∀ n, 16^s ≤ n → |z n - p n| ≤ (C*√(s:ℝ))^s) :
    max (_root_.Joint.radius W z (16^s)) (Tilt.tail p (16^s)/2) * (2:ℝ)^s ≤
      _root_.Joint.radius W (fun n => z n + ScalarObstruction.R T s n) (16^s) := by
  let B := (2*(C*√(s:ℝ)))^s
  have h1 : 1 ≤ C * √(s:ℝ) := one_le_mul_of_one_le_of_one_le hc
    (one_le_sqrt.mpr (by exact_mod_cast hs))
  have h2 : (2:ℝ) ≤ 2^s := le_self_pow₀ (by norm_num) hs.ne'
  have h3 : 1 ≤ (C * √(s:ℝ))^s := one_le_pow₀ h1
  have hB : (C * √(s:ℝ))^s + 1 ≤ B := by
    unfold B
    rw [mul_pow (2:ℝ)]
    linarith [mul_le_mul_of_nonneg_right h2 (zero_le_one.trans h3)]
  have hb (n : ℕ) (hn : 16^s ≤ n) : |z n| ≤ B := by
    have h := abs_sub_le (z n) (p n) 0
    rw [sub_zero,sub_zero,abs_of_nonneg (hp n hn).1] at h
    exact h.trans ((add_le_add (hz n hn) (hp n hn).2).trans hB)
  have hE : _root_.Joint.radius W z (16^s) ≤ B := by
    apply (_root_.Joint.minimax (W:=W) hb).2
    exact ⟨fun _ => 0,fun n hn => by simpa using hb n hn⟩
  have hP : Tilt.tail p (16^s) ≤ 1 := by
    refine csSup_le ⟨_,16^s,le_rfl,rfl⟩ ?_
    rintro _ ⟨n,hn,rfl⟩
    exact (hp n hn).2
  have hmax := mul_le_mul_of_nonneg_right (max_le hE
    (by linarith : Tilt.tail p (16^s)/2 ≤ B)) (by positivity : 0 ≤ (2:ℝ)^s)
  have hobs := ScalarObstruction.obstruction (zero_lt_one.trans_le ht) W z hr hs
    (by positivity : 0 < (16:ℕ)^s) ht (scale_sixteen s).le hb
  rw [he,show (8*C*√(s:ℝ))^s = B * (2:ℝ)^s * 2^s by
    unfold B
    rw [← mul_pow,← mul_pow]
    congr 1
    ring] at hobs
  have hb0 : 0 ≤ B := by linarith
  have h4 := mul_le_mul_of_nonneg_left h2 (mul_nonneg hb0 (pow_nonneg (by norm_num : (0:ℝ) ≤ 2) s))
  have h5 := mul_le_mul_of_nonneg_left h2 hb0
  linarith

open Minimax Minimax.A002956Result

/-- For every positive reference term fitting the original count, the perturbed
target has an exponentially larger minimax radius along this moving tail. -/
theorem scalar_pair_of {S : ℕ → ℝ} {C : ℝ} (hc : 0 < C) (hs : ∀ n, 0 ≤ S n)
    (hz : ∀ s : ℕ, 0 < s → ∀ n, |Z s n - X n ^ s * S n| ≤ (C * √(s:ℝ))^s) :
    ∃ T : ℝ, 1 ≤ T ∧ ∀ᶠ s : ℕ in atTop,
      max (E s (16^s)) (P S s (16^s)/2) * (2:ℝ)^s ≤
        _root_.Joint.radius (observe (Design.design s))
          (fun n => Z s n + ScalarObstruction.R T s n) (16^s) := by
  have hm := moment_type (S:=S) hc hs hz
  obtain ⟨A,ha,hh⟩ := _root_.Joint.moments_coarse (x:=X) (fun _ => sqrt_nonneg _)
    hs hm.1 hm.2.2
  let B := max 1 C
  have hB : 1 ≤ B := le_max_left _ _
  let T := 8*B*(8*exp 2)
  have hT : 1 ≤ T := by
    have h : 1 ≤ exp 2 := Real.one_le_exp_iff.mpr (by norm_num)
    unfold T
    exact one_le_mul_of_one_le_of_one_le (by linarith) (by linarith)
  have he : T / (8*exp 2) = 8*B := mul_div_cancel_right₀ _ (by positivity)
  refine ⟨T,hT,?_⟩
  filter_upwards [scalar_tail ha hh,eventually_gt_atTop 0] with s hp hs0
  refine scalar_compare (observe (Design.design s)) (Z s) (fun n => X n^s*S n)
    ?_ hs0 hB hT he ?_ ?_
  · intro i m
    obtain ⟨j,hj,hij,_⟩ := profile_returns (Design.design_pos s) s i m
    exact ⟨j,hj,hij⟩
  · intro n hn
    exact ⟨mul_nonneg (pow_nonneg (sqrt_nonneg _) _) (hs n),hp n hn⟩
  · intro n _
    exact (hz s hs0 n).trans (pow_le_pow_left₀ (by positivity)
      (mul_le_mul_of_nonneg_right (le_max_right 1 C) (sqrt_nonneg _)) _)

/-- The positive scalar envelope and coefficient floor cannot by themselves
control the shifted target. This does not disprove a formula specific to Z. -/
theorem scalar_pair :
    ∃ (S : ℕ → ℝ) (C T : ℝ), 0 < C ∧ 1 ≤ T ∧ (∀ n, 0 ≤ S n) ∧
      (∀ s : ℕ, 0 < s → ∀ n, |Z s n - X n ^ s * S n| ≤ (C * √(s:ℝ))^s) ∧
      ∀ᶠ b : ℕ in atTop, let s := degree b;
        max (sharp (s+1)) (P S s (16^s)/2) * (2:ℝ)^s ≤
          _root_.Joint.radius (observe (Design.design s))
            (fun n => Z s n + ScalarObstruction.R T s n) (16^s) := by
  obtain ⟨S,C,hc,hs,_,h⟩ := moment_bounds
  have hz : ∀ s : ℕ, 0 < s → ∀ n, |Z s n - X n ^ s * S n| ≤ (C * √(s:ℝ))^s :=
    fun s hs n => (h s hs n).2
  obtain ⟨T,hT,hp⟩ := scalar_pair_of hc hs hz
  refine ⟨S,C,T,hc,hT,hs,hz,?_⟩
  filter_upwards [degree_top.eventually hp] with b hb
  have hj := (degree_spec b).1.trans_lt (degree_spec b).2
  have hl := (floor_bound hj (by positivity : 0 < (16:ℕ)^(degree b))).1
  apply le_trans _ hb
  exact mul_le_mul_of_nonneg_right (max_le_max hl le_rfl) (by positivity)

end
end A002956.Joint
