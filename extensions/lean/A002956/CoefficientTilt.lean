import A002956.CoefficientStrip

namespace A002956.Euler
open Finset Real LiftedParts Descent Elementary Filter
noncomputable section

/-- The Euler-product logarithmic saving for each of the colors after the first. -/
theorem color_saving (g : ℕ) {u a y : ℝ} (hu : 0<u) (ha : 0<a) (hy : 0<y)
    (rel : u*√y=a) :
    exp (-(g:ℝ)*(1/2*log (1+2/u))) * y^colorOrder (g+1) ≤ a^((g:ℝ)/2) := by
  have ht : √y/a ≤ 1+2/u := by
    rw [← rel,show √y/(u*√y)=1/u by field_simp; ring]
    linarith [div_pos zero_lt_one hu, show 2/u=2*(1/u) by ring]
  have hh := Real.log_le_log (by positivity) ht
  rw [Real.log_div (by positivity) ha.ne',Real.log_sqrt hy.le] at hh
  apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
  rw [Real.log_mul (by positivity) (by positivity),log_exp,log_rpow hy,log_rpow ha,colorOrder]
  push_cast
  linarith [mul_le_mul_of_nonneg_left hh (show 0≤(g:ℝ) by positivity)]

theorem tilt_reduction {C : ℝ} (hc : 0<C)
    (h : ∀ u : ℝ, 0<u → ∀ m : ℕ, (partitions 1 m:ℝ)*exp (-u)^m ≤ C*u^2*exp (Real.pi^2/6/u))
    (g : ℕ) {m : ℕ} (hm : 0<m) :
    (partitions (g+1) m:ℝ) ≤ C * t ((g+1)*m) (g+1)^2 *
      (exp (-(g:ℝ)*(1/2*log (1+2/t ((g+1)*m) (g+1)))) * Z ((g+1)*m)) := by
  let u := t ((g+1)*m) (g+1)
  have hu : 0<u := t_pos (Nat.mul_pos (Nat.succ_pos g) hm) (Nat.succ_pos g)
  have hx := exp_pos (-u)
  have hx' := exp_lt_one_iff.mpr (neg_lt_zero.mpr hu)
  obtain ⟨hp,he⟩ := box_log g m hu
  have h1 := strip_color g m hx hx' (by positivity) (h u hu)
  have h2 := (le_div_iff₀ (pow_pos hx m)).mpr h1
  apply h2.trans
  rw [mul_assoc, mul_div_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have hopt : (((g+1:ℕ):ℝ))*(Real.pi^2/6/u) + m*u = c*Real.sqrt ↑((g+1)*m) :=
    optimum (Nat.succ_pos g) hm
  rw [Nat.cast_add,Nat.cast_one] at hopt
  apply (Real.log_le_log_iff (by positivity) (mul_pos (exp_pos _) (zpos _))).mp
  rw [Real.log_div (by positivity) (by positivity),Real.log_mul (exp_pos _).ne' hp.ne',
    Real.log_pow,Real.log_exp,Real.log_exp,Real.log_mul (exp_pos _).ne' (zpos _).ne',
    Real.log_exp,Z,Real.log_exp]
  change _ ≤ -(g:ℝ)*(1/2*log (1+2/u)) + c*√↑((g+1)*m)
  linarith

theorem tilt_upper {C : ℝ} (hc : 0<C)
    (h : ∀ u : ℝ, 0<u → ∀ m : ℕ, (partitions 1 m:ℝ)*exp (-u)^m ≤ C*u^2*exp (Real.pi^2/6/u))
    (g : ℕ) (hg : 0<g) :
    ∃ U : ℝ, 0≤U ∧ ∀ᶠ m : ℕ in atTop,
      partitionPart g m * (m:ℝ)^colorOrder g * m ≤ U*exp (c*√((g:ℝ)*m)) := by
  cases g with
  | zero => omega
  | succ g =>
    let a := c/2*√↑(g+1:ℕ)
    have ha : 0<a := by have := c_pos; unfold a; positivity
    refine ⟨C*a^2*a^((g:ℝ)/2),by positivity,?_⟩
    filter_upwards [eventually_gt_atTop (0:ℕ)] with m hm
    let n := (g+1)*m
    let u := t n (g+1)
    have hu : 0<u := t_pos (Nat.mul_pos (Nat.succ_pos g) hm) (Nat.succ_pos g)
    have hm' : (0:ℝ)<m := by exact_mod_cast hm
    have rel : u*√(m:ℝ)=a := by
      unfold u n t a
      rw [Nat.cast_mul,Real.sqrt_mul (by positivity)]
      have hs : 0<√↑(g+1:ℕ) := by positivity
      have hp : 0<√(m:ℝ) := by positivity
      field_simp only [hs.ne',hp.ne',show (2:ℝ)≠0 by norm_num]
      ring_nf
      rw [Real.sq_sqrt (by positivity)]
      ring
    have h2 : u^2*(m:ℝ)=a^2 := by
      rw [← rel,mul_pow,Real.sq_sqrt hm'.le]
    have hz := zpos n
    have save := color_saving g hu ha hm' rel
    have ham : Z n = exp (c*√(↑(g+1:ℕ)*(m:ℝ))) := by rw [Z,show n=(g+1)*m from rfl,Nat.cast_mul]
    apply (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (tilt_reduction hc h g hm)
        (by positivity : 0≤(m:ℝ)^colorOrder (g+1))) hm'.le).trans
    rw [← ham]
    calc
      _ = C*a^2*(exp (-(g:ℝ)*(1/2*log (1+2/u)))*(m:ℝ)^colorOrder (g+1))*Z n := by
        rw [← h2]
        unfold u n
        ring
      _ ≤ _ := by gcongr

end
end A002956.Euler
